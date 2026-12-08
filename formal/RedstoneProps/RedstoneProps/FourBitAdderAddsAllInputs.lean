import RedstoneProps.FourBitAdderAddsAllInputs.Table
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A00
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A01
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A02
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A03
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A04
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A05
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A06
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A07
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A08
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A09
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A10
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A11
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A12
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A13
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A14
import RedstoneProps.FourBitAdderAddsAllInputs.Flip.A15

/-!
# The 4-bit adder, one lever at a time: all 4608 single levers

`Table.lean` proves that the adder, started with all levers off, comes to rest in the
canonical level `settled a b c` of its input. This file is about the adder as a machine that
is used again: it starts from a canonical level, with any of the 512 inputs, and one of the
nine levers is used, switched on or switched off. Each of the 512 × 9 = 4608 runs is followed
game tick by game tick until the level is at rest again (`Flip/A00B00C0.lean` to
`Flip/A15B15C1.lean`, nine runs each, written by the command `flip_row` of `Case.lean`).

What is proved, about the real rules of the model:

* `settled_quiescent`: each of the 512 canonical levels is at rest, and its lamps show
  `a + b + c`. A canonical level is loaded raw (`Level.ofCells`); this says it is a level the
  rules leave as it is.
* `flips`: for all `a b : Fin 16`, `c : Bool` and every lever `i : Fin 9` (0 to 3 the bits of
  `a`, 4 to 7 the bits of `b`, 8 the carry in), the lever is used on `settled a b c`. After 33
  game ticks, and after any number of game ticks more, every block of the level is the block
  of the canonical level of the new input `flip a b c i`, the five lamps show the new sum, the
  level is at rest, and the model has reached no bound. This covers levers switched *off*, and
  carries that are taken back: the runs of `Table.lean` only switch levers on.

What is **not** proved here:

* **A sequence of levers.** `flips` starts from the canonical level, and ends in a level that
  has the blocks of a canonical level. The two are not the same level: the level after a run
  has a later game time, and it remembers which torches switched in the last 60 game ticks
  (`Level.recentTorchToggles`), because a torch that switches eight times in that time burns
  out. So `flips` cannot be applied to its own result, and no statement about two levers one
  after the other follows from this file. It is the rules that stand in the way, not the
  method: a lever switched to and fro fast enough does burn a torch of the adder out.
* Two or more levers used before the same game tick on a level other than the one with all
  levers off (`Table.lean` is that case), and a lever used while the adder is not at rest.
-/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

open Redstone.Theorems.Arithmetic Redstone.Theorems.Arithmetic.FourBitAdder

/-- A level that is loaded raw is at rest when none of its blocks has a block entity that the
game ticks: nothing is scheduled in it, and the light engine has seen its blocks. -/
theorem quiescent_ofCells (cells : List (Pos × Block))
    (h : (Level.ofCells cells).blockEntityTickers = []) : (Level.ofCells cells).Quiescent := by
  have e1 : (Level.ofCells cells).ticks = [] := rfl
  have e2 : (Level.ofCells cells).ticksToRun = [] := rfl
  have e3 : (Level.ofCells cells).fluidTicks = [] := rfl
  have e4 : (Level.ofCells cells).fluidTicksToRun = [] := rfl
  have e5 : (Level.ofCells cells).blockEvents = [] := rfl
  have e6 : (Level.ofCells cells).entities = [] := rfl
  have e7 : (Level.ofCells cells).pendingBlockEntityTickers = [] := rfl
  have e8 : (Level.ofCells cells).tickedBlockEntities = [] := rfl
  have e9 : (Level.ofCells cells).handlingTick = false := rfl
  have e10 : (Level.ofCells cells).tickingBlockEntities = false := rfl
  have e11 : (Level.ofCells cells).randomTickSpeed = 0 := rfl
  have e12 : (Level.ofCells cells).updateStack = [] := rfl
  have e13 : (Level.ofCells cells).lightWorld = (Level.ofCells cells).world := rfl
  simp [Level.Quiescent, Level.quiescent, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
    e13, h]

assert_standard_axioms quiescent_ofCells

/-- Two levels with the same blocks show the same number on their lamps. -/
theorem lampsShow_congr {l l' : Level} (h : l.world = l'.world) (ps : List Pos) (n : ℕ) :
    LampsShow l ps n → LampsShow l' ps n := by
  have hb : l.blocksAt ps = l'.blocksAt ps :=
    congrArg (fun w : World => ps.map w.blockAt) h
  intro hl
  exact ⟨hb ▸ hl.1, hl.2⟩

assert_standard_axioms lampsShow_congr

/-- No block of the canonical levels of the inputs with a given `a` has a block entity that the
game ticks. -/
def noTickers (a : ℕ) : Bool :=
  (List.range 16).all fun b =>
    decide ((settled a b false).blockEntityTickers = []) &&
      decide ((settled a b true).blockEntityTickers = [])

theorem noTickers_0 : noTickers 0 = true := by circuit_decide

theorem noTickers_1 : noTickers 1 = true := by circuit_decide

theorem noTickers_2 : noTickers 2 = true := by circuit_decide

theorem noTickers_3 : noTickers 3 = true := by circuit_decide

theorem noTickers_4 : noTickers 4 = true := by circuit_decide

theorem noTickers_5 : noTickers 5 = true := by circuit_decide

theorem noTickers_6 : noTickers 6 = true := by circuit_decide

theorem noTickers_7 : noTickers 7 = true := by circuit_decide

theorem noTickers_8 : noTickers 8 = true := by circuit_decide

theorem noTickers_9 : noTickers 9 = true := by circuit_decide

theorem noTickers_10 : noTickers 10 = true := by circuit_decide

theorem noTickers_11 : noTickers 11 = true := by circuit_decide

theorem noTickers_12 : noTickers 12 = true := by circuit_decide

theorem noTickers_13 : noTickers 13 = true := by circuit_decide

theorem noTickers_14 : noTickers 14 = true := by circuit_decide

theorem noTickers_15 : noTickers 15 = true := by circuit_decide

theorem noTickers_all (a : ℕ) (ha : a < 16) : noTickers a = true := by
  interval_cases a
  exacts [noTickers_0, noTickers_1, noTickers_2, noTickers_3, noTickers_4, noTickers_5,
    noTickers_6, noTickers_7, noTickers_8, noTickers_9, noTickers_10,
    noTickers_11, noTickers_12, noTickers_13, noTickers_14, noTickers_15]

assert_standard_axioms noTickers_all

/-- **Every canonical level is at rest**, shows the sum of its input, and has reached no bound
of the model. That it is at rest is read off the level itself: it is a raw load without a
ticking block entity. That its lamps show the sum follows from `sums`: the adder comes to rest
in a level with these blocks and with the lamps at `a + b + c`. -/
theorem settled_quiescent (a b : Fin 16) (c : Bool) :
    (settled a b c).Quiescent ∧ LampsShow (settled a b c) lamps (a + b + c.toNat) ∧
      (settled a b c).overflow = false := by
  have h := noTickers_all a a.isLt
  simp only [noTickers, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have h := h b b.isLt
  have hs := sums a b a.isLt b.isLt c 0
  exact ⟨quiescent_ofCells _ (by cases c; exacts [h.1, h.2]),
    lampsShow_congr hs.world lamps _ hs.shows, rfl⟩

assert_standard_axioms settled_quiescent

/-- All 4608 runs, with natural numbers. -/
theorem flips_nat (a b : ℕ) (ha : a < 16) (hb : b < 16) (c : Bool) (i : ℕ) (hi : i < 9)
    (n : ℕ) : Flips a b c i n := by
  interval_cases a
  exacts [flipsA_0 b hb c i hi n, flipsA_1 b hb c i hi n, flipsA_2 b hb c i hi n,
    flipsA_3 b hb c i hi n, flipsA_4 b hb c i hi n, flipsA_5 b hb c i hi n,
    flipsA_6 b hb c i hi n, flipsA_7 b hb c i hi n, flipsA_8 b hb c i hi n,
    flipsA_9 b hb c i hi n, flipsA_10 b hb c i hi n, flipsA_11 b hb c i hi n,
    flipsA_12 b hb c i hi n, flipsA_13 b hb c i hi n, flipsA_14 b hb c i hi n,
    flipsA_15 b hb c i hi n]

assert_standard_axioms flips_nat

/-- **One lever, used on the adder at rest with any input.** The lever number `i` is used on
the canonical level of the input `(a, b, c)`. After 33 game ticks, and after any number `n` of
game ticks more, every block is the block of the canonical level of the new input
`flip a b c i`, the lamps show the new sum, the level is at rest, and the model has reached no
bound. -/
theorem flips (a b : Fin 16) (c : Bool) (i : Fin 9) (n : ℕ) :
    (rules.runSchedule (.first [.use (lever i) .south] (33 + n)) (settled a b c)).world =
        (settled (flip a b c i).1 (flip a b c i).2.1 (flip a b c i).2.2).world ∧
      LampsShow (rules.runSchedule (.first [.use (lever i) .south] (33 + n)) (settled a b c))
          lamps ((flip a b c i).1 + (flip a b c i).2.1 + (flip a b c i).2.2.toNat) ∧
      (rules.runSchedule (.first [.use (lever i) .south] (33 + n)) (settled a b c)).Quiescent ∧
      (rules.runSchedule (.first [.use (lever i) .south] (33 + n)) (settled a b c)).overflow =
        false :=
  have h := flips_nat a b a.isLt b.isLt c i i.isLt n
  ⟨h.world, h.shows, h.quiescent, h.overflow⟩

assert_standard_axioms flips

end Redstone.Exhaustive.FourBitAdder
