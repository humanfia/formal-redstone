import RedstoneProps.RepeaterLatchFollowsAndHolds.Observe

/-!
# The analog memory cell (comparator loop)

Two comparators side by side, pointing in opposite directions, each with its output in a
stone block, and one piece of dust next to each block that leads into the rear of the other
comparator. A comparator powers the block at its output with its own strength, and dust next
to a powered block takes the strength of the block without loss, so the signal goes round the
loop with gain one: whatever strength is in the loop stays there. This is the memory cell
that keeps a signal strength, 0 to 15, instead of one bit.

```
z = -2:  .  .  R  .        R: lever (reset), r: dust from the lever to the side of A
z = -1:  .  .  r  .        W: lever (write), a: dust at the rear of A
z =  0:  W  a  A  #        A: comparator pointing east, in subtraction mode
z =  1:  .  #  B  b        B: comparator pointing west, #: stone, b: dust at the rear of B
     x = -2 -1  0  1       y = 1, seen from above, on a stone floor
```

The first comparator is in subtraction mode and has the reset line at its side: with the
reset lever on, its output is the stored strength minus 15, which is zero, and the loop
empties. The write lever stands next to the dust at the rear of `A` and puts 15 into the loop.

`cell s` is the cell that holds the strength `s`: both pieces of dust at power `s`, both
comparators with output `s` (lit when `s > 0`), both levers off. It is a raw load. `cell 0`
is the cell as one builds it, `cell 15` is reached from it with the write lever
(`write_stores_15`), and every `cell s` goes back to `cell 0` with the reset lever. That the
cells with `0 < s < 15` are states the game reaches is *not* proved here: it takes an input
line that brings the strength `s` to the rear dust, which this level does not have.

What is proved:

* **It holds every strength for ever.** For every `s` from 0 to 15, `cell s` is at rest
  (`cell_quiescent`), so after any number of game ticks the two pieces of dust and the two
  comparators still have the strength `s` (`holds_for_ever`).
* **Write.** The write lever is used before game tick 1. The first comparator gives 15 after
  game tick 2, the second after game tick 4, and the level is at rest after game tick 5.
  The lever is switched off before game tick 9, and the 15 stays: the level is then `cell 15`
  in its blocks and block entities, at rest (`write_stores_15`).
* **Reset, from every strength.** The reset lever is used before game tick 1 and again
  before game tick 7. For every `s`, after eight game ticks the blocks and the block entities
  are those of `cell 0`, and the level is at rest (`reset_clears`); from 15, game tick by game
  tick: the first comparator gives 0 after game tick 2, the second after game tick 4
  (`reset_timing`).

The model was not changed for this file.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.AnalogMemory

/-- The write lever. -/
def writeLever : Pos := ⟨-2, 1, 0⟩

/-- The reset lever. -/
def resetLever : Pos := ⟨0, 1, -2⟩

/-- The dust between the reset lever and the side of the first comparator. -/
def resetDust : Pos := ⟨0, 1, -1⟩

/-- The dust at the rear of the first comparator. -/
def rearA : Pos := ⟨-1, 1, 0⟩

/-- The first comparator: it points east and subtracts the reset line. -/
def comparatorA : Pos := ⟨0, 1, 0⟩

/-- The dust at the rear of the second comparator. -/
def rearB : Pos := ⟨1, 1, 1⟩

/-- The second comparator: it points west. -/
def comparatorB : Pos := ⟨0, 1, 1⟩

/-- The stone floor: six by four blocks. -/
def floor : List (Pos × Block) :=
  (List.range 6).flatMap fun x => (List.range 4).map fun z =>
    (⟨(x : ℤ) - 3, 0, (z : ℤ) - 2⟩, Block.plain .stone)

/-- The cell that holds the strength `s`. -/
def cell (s : Fin 16) : Level :=
  .ofCells (floor ++ [
    (writeLever, .lever ⟨.floor, .north, false⟩),
    (resetLever, .lever ⟨.floor, .north, false⟩),
    (resetDust, .redstoneWire ⟨.none, .side, 0, .side, .none⟩),
    (rearA, .redstoneWire ⟨.side, .none, s, .none, .side⟩),
    (comparatorA, .comparator ⟨.west, .subtract, decide (0 < s.val)⟩),
    (⟨1, 1, 0⟩, .plain .stone),
    (rearB, .redstoneWire ⟨.side, .none, s, .none, .side⟩),
    (comparatorB, .comparator ⟨.east, .compare, decide (0 < s.val)⟩),
    (⟨-1, 1, 1⟩, .plain .stone)])
    [(comparatorA, .comparator { output := s.val }), (comparatorB, .comparator { output := s.val })]

/-- The output a comparator at `p` has stored, and whether it is lit. -/
def outputAt? (l : Level) (p : Pos) : Option (ℕ × Bool) :=
  match l.blockEntities p, l.blockAt p with
  | some (.comparator c), .comparator s => some (c.output, s.powered)
  | _, _ => none

/-- What the loop holds: the power of the dust at the rear of `A`, the output of `A`, the
power of the dust at the rear of `B`, the output of `B`. -/
def loop (l : Level) : Option ℕ × Option (ℕ × Bool) × Option ℕ × Option (ℕ × Bool) :=
  (l.dustPower rearA, outputAt? l comparatorA, l.dustPower rearB, outputAt? l comparatorB)

/-- The loop of a cell that holds `s` everywhere. -/
def full (s : ℕ) : Option ℕ × Option (ℕ × Bool) × Option ℕ × Option (ℕ × Bool) :=
  (some s, some (s, decide (0 < s)), some s, some (s, decide (0 < s)))

/-- The loop does not change while only the clocks of the level move. -/
theorem loop_advance (l : Level) (n : ℕ) : loop (l.advance n) = loop l := rfl

assert_standard_axioms loop_advance

/-- Every cell is at rest, whatever strength it holds. -/
theorem cell_quiescent : ∀ s : Fin 16, (cell s).Quiescent := by circuit_decide

assert_standard_axioms cell_quiescent

/-- `cell s` holds `s` in both pieces of dust and in both comparators. -/
theorem loop_cell : ∀ s : Fin 16, loop (cell s) = full s.val ∧ (cell s).overflow = false := by
  circuit_decide

assert_standard_axioms loop_cell

/-- **The cell holds every strength for ever.** For every `s` from 0 to 15 and every number
`n` of game ticks, the cell that holds `s` still holds `s` after `n` game ticks. -/
theorem holds_for_ever (s : Fin 16) (n : ℕ) :
    loop (rules.steps n (cell s)) = full s.val ∧
      (rules.steps n (cell s)).overflow = false := by
  rw [rules.steps_of_quiescent (cell_quiescent s)]
  rw [loop_advance, Level.overflow_advance]
  exact loop_cell s

assert_standard_axioms holds_for_ever

/-- The empty cell, as it is built. -/
def empty : Level := cell 0

/-- The write lever is used before game tick 1 and again before game tick 9; 12 game ticks. -/
def writeSchedule : Schedule := .first [.use writeLever .up] 8 ++ .first [.use writeLever .up] 4

checkpoints write := writeSchedule from empty

-- The statement is a long conjunction of equations between tuples; finding that it is
-- decidable takes more steps than the default allows.
set_option synthInstance.maxSize 2000 in
/-- **Write.** The write lever is used before game tick 1: the dust at the rear of `A` has 15
at once, `A` gives 15 after game tick 2 and `B` after game tick 4, and the level is at rest
after game tick 5. The lever is switched off before game tick 9: the 15 stays, and after the
schedule the blocks and the block entities are those of `cell 15`, at rest. -/
theorem write_stores_15 :
    loop empty = full 0 ∧
      loop (rules.runSchedule (writeSchedule.take 1) empty) =
        (some 15, some (0, false), some 0, some (0, false)) ∧
      loop (rules.runSchedule (writeSchedule.take 2) empty) =
        (some 15, some (15, true), some 15, some (0, false)) ∧
      loop (rules.runSchedule (writeSchedule.take 3) empty) =
        (some 15, some (15, true), some 15, some (0, false)) ∧
      loop (rules.runSchedule (writeSchedule.take 4) empty) = full 15 ∧
      (rules.runSchedule (writeSchedule.take 5) empty).Quiescent ∧
      loop (rules.runSchedule (writeSchedule.take 9) empty) = full 15 ∧
      (rules.runSchedule writeSchedule empty).world = (cell 15).world ∧
      (rules.runSchedule writeSchedule empty).blockEntities = (cell 15).blockEntities ∧
      (rules.runSchedule writeSchedule empty).Quiescent ∧
      (rules.runSchedule writeSchedule empty).overflow = false := by
  rw [write_run_1, write_run_2, write_run_3, write_run_4, write_run_5, write_run_9, write_run]
  circuit_decide

assert_standard_axioms write_stores_15

/-- The reset lever is used before game tick 1 and again before game tick 7; 8 game ticks. -/
def resetSchedule : Schedule := .first [.use resetLever .up] 6 ++ .first [.use resetLever .up] 2

/-- The reset empties the cell `l`: after the reset schedule the blocks and the block entities
are those of the empty cell, the level is at rest, and the model stayed within its bounds. -/
def Clears (l : Level) : Prop :=
  (rules.runSchedule resetSchedule l).world = empty.world ∧
    (rules.runSchedule resetSchedule l).blockEntities = empty.blockEntities ∧
    (rules.runSchedule resetSchedule l).Quiescent ∧
    (rules.runSchedule resetSchedule l).overflow = false

/-- The cell that holds 0. -/
def holding0 : Level := cell ⟨0, by decide⟩

checkpoints reset0 := resetSchedule from holding0

theorem clears_0 : Clears holding0 := by
  unfold Clears
  rw [reset0_run]
  circuit_decide

assert_standard_axioms clears_0

/-- The cell that holds 1. -/
def holding1 : Level := cell ⟨1, by decide⟩

checkpoints reset1 := resetSchedule from holding1

theorem clears_1 : Clears holding1 := by
  unfold Clears
  rw [reset1_run]
  circuit_decide

assert_standard_axioms clears_1

/-- The cell that holds 2. -/
def holding2 : Level := cell ⟨2, by decide⟩

checkpoints reset2 := resetSchedule from holding2

theorem clears_2 : Clears holding2 := by
  unfold Clears
  rw [reset2_run]
  circuit_decide

assert_standard_axioms clears_2

/-- The cell that holds 3. -/
def holding3 : Level := cell ⟨3, by decide⟩

checkpoints reset3 := resetSchedule from holding3

theorem clears_3 : Clears holding3 := by
  unfold Clears
  rw [reset3_run]
  circuit_decide

assert_standard_axioms clears_3

/-- The cell that holds 4. -/
def holding4 : Level := cell ⟨4, by decide⟩

checkpoints reset4 := resetSchedule from holding4

theorem clears_4 : Clears holding4 := by
  unfold Clears
  rw [reset4_run]
  circuit_decide

assert_standard_axioms clears_4

/-- The cell that holds 5. -/
def holding5 : Level := cell ⟨5, by decide⟩

checkpoints reset5 := resetSchedule from holding5

theorem clears_5 : Clears holding5 := by
  unfold Clears
  rw [reset5_run]
  circuit_decide

assert_standard_axioms clears_5

/-- The cell that holds 6. -/
def holding6 : Level := cell ⟨6, by decide⟩

checkpoints reset6 := resetSchedule from holding6

theorem clears_6 : Clears holding6 := by
  unfold Clears
  rw [reset6_run]
  circuit_decide

assert_standard_axioms clears_6

/-- The cell that holds 7. -/
def holding7 : Level := cell ⟨7, by decide⟩

checkpoints reset7 := resetSchedule from holding7

theorem clears_7 : Clears holding7 := by
  unfold Clears
  rw [reset7_run]
  circuit_decide

assert_standard_axioms clears_7

/-- The cell that holds 8. -/
def holding8 : Level := cell ⟨8, by decide⟩

checkpoints reset8 := resetSchedule from holding8

theorem clears_8 : Clears holding8 := by
  unfold Clears
  rw [reset8_run]
  circuit_decide

assert_standard_axioms clears_8

/-- The cell that holds 9. -/
def holding9 : Level := cell ⟨9, by decide⟩

checkpoints reset9 := resetSchedule from holding9

theorem clears_9 : Clears holding9 := by
  unfold Clears
  rw [reset9_run]
  circuit_decide

assert_standard_axioms clears_9

/-- The cell that holds 10. -/
def holding10 : Level := cell ⟨10, by decide⟩

checkpoints reset10 := resetSchedule from holding10

theorem clears_10 : Clears holding10 := by
  unfold Clears
  rw [reset10_run]
  circuit_decide

assert_standard_axioms clears_10

/-- The cell that holds 11. -/
def holding11 : Level := cell ⟨11, by decide⟩

checkpoints reset11 := resetSchedule from holding11

theorem clears_11 : Clears holding11 := by
  unfold Clears
  rw [reset11_run]
  circuit_decide

assert_standard_axioms clears_11

/-- The cell that holds 12. -/
def holding12 : Level := cell ⟨12, by decide⟩

checkpoints reset12 := resetSchedule from holding12

theorem clears_12 : Clears holding12 := by
  unfold Clears
  rw [reset12_run]
  circuit_decide

assert_standard_axioms clears_12

/-- The cell that holds 13. -/
def holding13 : Level := cell ⟨13, by decide⟩

checkpoints reset13 := resetSchedule from holding13

theorem clears_13 : Clears holding13 := by
  unfold Clears
  rw [reset13_run]
  circuit_decide

assert_standard_axioms clears_13

/-- The cell that holds 14. -/
def holding14 : Level := cell ⟨14, by decide⟩

checkpoints reset14 := resetSchedule from holding14

theorem clears_14 : Clears holding14 := by
  unfold Clears
  rw [reset14_run]
  circuit_decide

assert_standard_axioms clears_14

/-- The cell that holds 15. -/
def holding15 : Level := cell ⟨15, by decide⟩

checkpoints reset15 := resetSchedule from holding15

theorem clears_15 : Clears holding15 := by
  unfold Clears
  rw [reset15_run]
  circuit_decide

assert_standard_axioms clears_15

/-- **Reset, from every strength.** For every `s` from 0 to 15: the reset lever is used
before game tick 1 and again before game tick 7; after eight game ticks the cell that held
`s` has the blocks and the block entities of the empty cell and is at rest. -/
theorem reset_clears (s : Fin 16) : Clears (cell s) := by
  fin_cases s
  exacts [clears_0, clears_1, clears_2, clears_3, clears_4, clears_5, clears_6, clears_7,
    clears_8, clears_9, clears_10, clears_11, clears_12, clears_13, clears_14, clears_15]

assert_standard_axioms reset_clears

-- The statement is a long conjunction of equations between tuples; finding that it is
-- decidable takes more steps than the default allows.
set_option synthInstance.maxSize 2000 in
/-- **The reset, game tick by game tick, from 15.** The reset lever is used before game tick
1: the reset line has 15 at once, `A` gives `15 - 15 = 0` after game tick 2 and the dust
behind its block goes out, `B` gives 0 after game tick 4 and the loop is empty. The lever is
switched off before game tick 7 and the loop stays empty. -/
theorem reset_timing :
    loop holding15 = full 15 ∧
      (rules.runSchedule (resetSchedule.take 1) holding15).dustPower resetDust = some 15 ∧
      loop (rules.runSchedule (resetSchedule.take 1) holding15) = full 15 ∧
      loop (rules.runSchedule (resetSchedule.take 2) holding15) =
        (some 15, some (0, false), some 0, some (15, true)) ∧
      loop (rules.runSchedule (resetSchedule.take 3) holding15) =
        (some 15, some (0, false), some 0, some (15, true)) ∧
      loop (rules.runSchedule (resetSchedule.take 4) holding15) = full 0 ∧
      (rules.runSchedule (resetSchedule.take 7) holding15).dustPower resetDust = some 0 ∧
      loop (rules.runSchedule (resetSchedule.take 7) holding15) = full 0 ∧
      (rules.runSchedule (resetSchedule.take 7) holding15).overflow = false := by
  rw [reset15_run_1, reset15_run_2, reset15_run_3, reset15_run_4, reset15_run_7]
  circuit_decide

assert_standard_axioms reset_timing

end Redstone.Theorems.Memory.AnalogMemory
