import RedstoneProps.ComparatorDelayIsTwoTicks.Common
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The analog maximum: two signals into one piece of dust

Two comparators point at the same piece of redstone dust from opposite sides. Redstone dust
takes the strongest signal it is given, so its power is the maximum of the two strengths. This
is the analog OR: two lines of different strength that meet do not add up.

```
y = 1, seen from above, x to the right, on a stone floor
z = 0:  A  >  d  <  B     A, B: two cakes, the sources
    x = -2 … 2            >, <: the comparators that read them    d: redstone dust
```

A comparator reads `14 - 2 * bites` from a cake. The two cakes are eaten bite by bite in the
order A, B, B, B, A, A, A, B, A, A, B, B, B, A, so that now one and now the other is the
stronger, they are equal five times, and in the end both are gone. What is proved:

* `circuit_quiescent`: the level as built is at rest, with both strengths and the dust at 14.
* `table`: four game ticks after each of the fourteen bites, the two strengths and the power of
  the dust; the level is at rest each time.
* `is_max`: in every row of that table the power of the dust is the maximum of the two
  strengths.
* `dust_trace`: the power of the dust after every game tick of the run. It changes in the second
  game tick after a bite that lowers the maximum, and not at all after any other bite.

The statement about dust for all strengths, that the power of a piece of dust is the strongest
signal it is given and one less than the strongest neighbouring dust, is
`formal/RedstoneProps/RedstoneProps/DustPowersOnlyWhereConnected.lean`; here it is seen on a level
for fifteen pairs of strengths.

Not proved: the odd strengths and 15 (the sources are cakes). The maximum of two *lines* of
dust that merge, where each line also loses one per piece of dust, is `MaxLines.lean`.

The level is loaded raw, with the block entities of the comparators as the model leaves them
when the circuit is built block by block.
-/

set_option Elab.async false

namespace Redstone.Theorems.Analog.Max

open Redstone.Theorems.Pulse

/-- The first cake. -/
def cakeA : Pos := ⟨-2, 1, 0⟩

/-- The comparator that reads the first cake. -/
def cmpA : Pos := ⟨-1, 1, 0⟩

/-- The dust between the two comparators: the output. -/
def out : Pos := ⟨0, 1, 0⟩

/-- The comparator that reads the second cake. -/
def cmpB : Pos := ⟨1, 1, 0⟩

/-- The second cake. -/
def cakeB : Pos := ⟨2, 1, 0⟩

/-- Two whole cakes, two comparators and the dust between them. -/
def circuit : Level :=
  .ofCells [
    (⟨-2, 0, 0⟩, .plain .stone),
    (⟨-1, 0, 0⟩, .plain .stone),
    (⟨0, 0, 0⟩, .plain .stone),
    (⟨1, 0, 0⟩, .plain .stone),
    (⟨2, 0, 0⟩, .plain .stone),
    (⟨-2, 1, 0⟩, blk% "minecraft:cake[bites=0]"),
    (⟨-1, 1, 0⟩, blk% "minecraft:comparator[facing=west,mode=compare,powered=true]"),
    (⟨0, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=14,south=none,west=side]"),
    (⟨1, 1, 0⟩, blk% "minecraft:comparator[facing=east,mode=compare,powered=true]"),
    (⟨2, 1, 0⟩, blk% "minecraft:cake[bites=0]")]
  [
    (⟨-1, 1, 0⟩, .comparator { output := 14 }),
    (⟨1, 1, 0⟩, .comparator { output := 14 })]

/-- What is observed: the strength of the first signal, of the second, and the power of the
dust. -/
def observe (l : Level) : Option (ℕ × ℕ × ℕ) := do
  return (← emitted l cmpA, ← emitted l cmpB, ← l.dustPower out)

/-- The power of the dust. -/
def power (l : Level) : Option ℕ := l.dustPower out

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- One bite of the first cake and four game ticks. -/
def biteA : Schedule := .first [.use cakeA .up] 4

/-- One bite of the second cake and four game ticks. -/
def biteB : Schedule := .first [.use cakeB .up] 4

/-- Fourteen bites, four game ticks apart; 56 game ticks. -/
def schedule : Schedule :=
  biteA ++ biteB ++ biteB ++ biteB ++ biteA ++ biteA ++ biteA ++
    biteB ++ biteA ++ biteA ++ biteB ++ biteB ++ biteB ++ biteA

checkpoints state := schedule from circuit

/-- The level as built is at rest, with both strengths and the dust at 14. -/
theorem circuit_quiescent : circuit.Quiescent ∧ observe circuit = some (14, 14, 14) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The table.** The two strengths and the power of the dust four game ticks after each of
the fourteen bites; the level is at rest each time. -/
theorem table :
    after observe schedule circuit [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56] =
        [some (12, 14, 14), some (12, 12, 12), some (12, 10, 12), some (12, 8, 12),
          some (10, 8, 10), some (8, 8, 8), some (6, 8, 8), some (6, 6, 6), some (4, 6, 6),
          some (2, 6, 6), some (2, 4, 4), some (2, 2, 2), some (2, 0, 2), some (0, 0, 0)] ∧
      after atRest schedule circuit [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56] =
        List.replicate 14 true ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_4, state_run_8, state_run_12, state_run_16, state_run_20, state_run_24,
    state_run_28, state_run_32, state_run_36, state_run_40, state_run_44, state_run_48,
    state_run_52, state_run_56, state_run]
  circuit_decide

assert_standard_axioms table

/-- **The dust has the maximum.** In every row of the table the power of the dust is the
maximum of the two strengths. -/
theorem is_max :
    (after observe schedule circuit [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56]).all
        (fun t => t.any fun t => t.2.2 == max t.1 t.2.1) = true := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_4, state_run_8, state_run_12, state_run_16, state_run_20, state_run_24,
    state_run_28, state_run_32, state_run_36, state_run_40, state_run_44, state_run_48,
    state_run_52, state_run_56]
  circuit_decide

assert_standard_axioms is_max

/-- **The dust, game tick by game tick**: its power after each of the 56 game ticks. -/
theorem dust_trace :
    after power schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
      42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56] =
        List.replicate 5 (some 14) ++ List.replicate 12 (some 12) ++ List.replicate 4 (some 10) ++
          List.replicate 8 (some 8) ++ List.replicate 12 (some 6) ++ List.replicate 4 (some 4) ++
          List.replicate 8 (some 2) ++ List.replicate 3 (some 0) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 56
  circuit_decide

assert_standard_axioms dust_trace

end Redstone.Theorems.Analog.Max
