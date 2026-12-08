import RedstoneProps.HopperChainTakesSevenTicksPerHop.Common
import RedstoneProps.ShiftInvarianceWithHoppers

/-!
# Four hoppers in a ring: the item goes round for ever

Four hoppers, each pointing into the next, and one item: the smallest hopper loop. Loops of
hoppers that carry an item round are what item timers are built on; this ring of four, with
nothing reading it, is our own layout, chosen as the smallest loop that is not the pair of
`Bounce.lean`.

Seen from above, `x` to the right and `z` downwards, all at `y = 1`:

```
z = 0:   A→  B↓        A = (0, 1, 0) faces east,  B = (1, 1, 0) faces south
z = 1:   D↑  ←C        C = (1, 1, 1) faces west,  D = (0, 1, 1) faces north
```

The hopper `A` holds one piece of redstone at the start; the hoppers are ticked in the order
A, B, C, D. The item moves on **every 7 game ticks**: it is in `B` after game tick 1, in `C`
after game tick 8, in `D` after game tick 15, back in `A` after game tick 22, in `B` again
after game tick 29, and so on. A round takes **28 game ticks**.

Why 7 and not 8: the hopper that receives the item while it is empty gets a cooldown of 8
game ticks if it has not been ticked yet in this game tick, and is then ticked, which brings
it to 7; if it has been ticked already it gets 7 (`Container.tryMoveInItem`). `B`, `C` and `D`
are ticked after the hopper that fills them, `A` is ticked before `D`: either way the receiver
is ready 7 game ticks later.

What is proved:

* `round`: where the item is after the game ticks 1, 7, 8, 14, 15, 21, 22, 28 and 29.
* `cycle`: a cycle certificate. The 28 game ticks from game tick 29 to game tick 57 take the
  level to itself, moved on in time by 28 game ticks, the time stamps of the four hoppers
  included (`Rules.CycleStamped`).
* `level_for_ever`, `counts_for_ever`, `overflow_for_ever`: **the ring runs for ever.** The
  level is of the class `ShiftInvariant.Depot`, for which a game tick commutes with the time
  shift (`formal/RedstoneProps/RedstoneProps/ShiftInvarianceWithHoppers.lean`); so `n` game ticks
  after game tick 29 the level is the level after game tick `29 + n % 28` of the run, moved on in
  time, for every `n`: the item is in `B` while `n % 28 < 7`, in `C` while `7 ≤ n % 28 < 14`, in `D`
  while `14 ≤ n % 28 < 21`, and in `A` otherwise.

The level is loaded raw, with all four hoppers off cooldown; a level with a hopper is never
quiescent.
-/

set_option Elab.async false

namespace Redstone.Theorems.Hopper.ForeverRing

/-- The hopper that holds the item at the start; it faces east. -/
def a : Pos := ⟨0, 1, 0⟩

/-- The second hopper, which faces south. -/
def b : Pos := ⟨1, 1, 0⟩

/-- The third hopper, which faces west. -/
def c : Pos := ⟨1, 1, 1⟩

/-- The fourth hopper, which faces north, into the first. -/
def d : Pos := ⟨0, 1, 1⟩

/-- Four hoppers in a ring; the first holds one piece of redstone. They are ticked in the
order `a`, `b`, `c`, `d`. -/
def circuit : Level :=
  .ofCells [(a, .hopper ⟨true, .east⟩), (b, .hopper ⟨true, .south⟩), (c, .hopper ⟨true, .west⟩),
      (d, .hopper ⟨true, .north⟩)]
    [(a, .hopper { items := (Inventory.empty 5).setItem 0 (.of "minecraft:redstone" 1) })]

/-- 57 game ticks without input. -/
def schedule : Schedule := .idle 57

checkpoints state := schedule from circuit

/-- The number of items in the four hoppers, in the order of the ring. -/
def counts (l : Level) : Option (ℕ × ℕ × ℕ × ℕ) := do
  return (← count l a, ← count l b, ← count l c, ← count l d)

/-- At the start the item is in the first hopper, and the hoppers are ticked in the order of
the ring. -/
theorem start : counts circuit = some (1, 0, 0, 0) ∧ circuit.blockEntityTickers = [a, b, c, d] := by
  circuit_decide

assert_standard_axioms start

/-- **The item moves on every 7 game ticks.** -/
theorem round :
    counts (rules.runSchedule (schedule.take 1) circuit) = some (0, 1, 0, 0) ∧
      counts (rules.runSchedule (schedule.take 7) circuit) = some (0, 1, 0, 0) ∧
      counts (rules.runSchedule (schedule.take 8) circuit) = some (0, 0, 1, 0) ∧
      counts (rules.runSchedule (schedule.take 14) circuit) = some (0, 0, 1, 0) ∧
      counts (rules.runSchedule (schedule.take 15) circuit) = some (0, 0, 0, 1) ∧
      counts (rules.runSchedule (schedule.take 21) circuit) = some (0, 0, 0, 1) ∧
      counts (rules.runSchedule (schedule.take 22) circuit) = some (1, 0, 0, 0) ∧
      counts (rules.runSchedule (schedule.take 28) circuit) = some (1, 0, 0, 0) ∧
      counts (rules.runSchedule (schedule.take 29) circuit) = some (0, 1, 0, 0) := by
  rw [state_run_1, state_run_7, state_run_8, state_run_14, state_run_15, state_run_21,
    state_run_22, state_run_28, state_run_29]
  circuit_decide

assert_standard_axioms round

/-- **The cycle certificate.** 28 game ticks take the level after game tick 29 to itself,
moved on in time by 28 game ticks: every block, the slots and cooldowns of the four hoppers,
their time stamps (28 later), every counter and the random number generator. -/
theorem cycle : rules.CycleStamped (rules.runSchedule (schedule.take 29) circuit) 28 0 := by
  rw [state_run_29]
  exact (Rules.steps_of_runs (k := 29) (m := 28) state_run_29 state_run_57
    (by circuit_decide)).trans (Level.eq_of_beqBlocks (by circuit_decide))

assert_standard_axioms cycle

/-- The level after game tick 29 is of the class for which a game tick commutes with the time
shift: four hoppers with their block entities, air, nothing scheduled, no entity. -/
theorem depot : ShiftInvariant.Depot (rules.runSchedule (schedule.take 29) circuit) := by
  rw [state_run_29]
  exact ShiftInvariant.Depot.of_depot (by circuit_decide)

assert_standard_axioms depot

/-- **The level for ever.** `n` game ticks after game tick 29 the level is the level after game
tick `29 + n % 28` of the run, moved on in time by the whole rounds
(`Level.shiftStamped`): the game time, the clock of the day if it runs, and the time stamps of
the four hoppers are `(n / 28) * 28` later, and nothing else differs. -/
theorem level_for_ever (n : ℕ) :
    rules.steps n (rules.runSchedule (schedule.take 29) circuit) =
      (rules.runSchedule (schedule.take (29 + n % 28)) circuit).shiftStamped ((n / 28) * 28)
        ((n / 28) * 0) :=
  ShiftInvariant.Depot.steps_cycleStamped_take cycle depot (by decide) (by circuit_decide) n

assert_standard_axioms level_for_ever

/-- The counts of the four hoppers do not depend on the time stamps. -/
theorem counts_shiftStamped (l : Level) (dt dc : ℕ) :
    counts (l.shiftStamped dt dc) = counts l := by
  unfold counts count
  rw [ShiftInvariant.containerItems_shiftStamped, ShiftInvariant.containerItems_shiftStamped,
    ShiftInvariant.containerItems_shiftStamped, ShiftInvariant.containerItems_shiftStamped]

assert_standard_axioms counts_shiftStamped

/-- Where the item is in the `i`-th game tick of a round that starts with the item in the
second hopper. -/
def place (i : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  some (if i < 7 then (0, 1, 0, 0) else if i < 14 then (0, 0, 1, 0)
    else if i < 21 then (0, 0, 0, 1) else (1, 0, 0, 0))

/-- One round, game tick by game tick: where the item is after the game ticks 29 to 56, and
that no bound of the model is reached. -/
theorem period (i : ℕ) (hi : i < 28) :
    counts (rules.runSchedule (schedule.take (29 + i)) circuit) = place i ∧
      (rules.runSchedule (schedule.take (29 + i)) circuit).overflow = false := by
  interval_cases i
  · change counts (rules.runSchedule (schedule.take 29) circuit) = _ ∧
      (rules.runSchedule (schedule.take 29) circuit).overflow = false
    rw [state_run_29]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 30) circuit) = _ ∧
      (rules.runSchedule (schedule.take 30) circuit).overflow = false
    rw [state_run_30]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 31) circuit) = _ ∧
      (rules.runSchedule (schedule.take 31) circuit).overflow = false
    rw [state_run_31]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 32) circuit) = _ ∧
      (rules.runSchedule (schedule.take 32) circuit).overflow = false
    rw [state_run_32]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 33) circuit) = _ ∧
      (rules.runSchedule (schedule.take 33) circuit).overflow = false
    rw [state_run_33]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 34) circuit) = _ ∧
      (rules.runSchedule (schedule.take 34) circuit).overflow = false
    rw [state_run_34]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 35) circuit) = _ ∧
      (rules.runSchedule (schedule.take 35) circuit).overflow = false
    rw [state_run_35]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 36) circuit) = _ ∧
      (rules.runSchedule (schedule.take 36) circuit).overflow = false
    rw [state_run_36]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 37) circuit) = _ ∧
      (rules.runSchedule (schedule.take 37) circuit).overflow = false
    rw [state_run_37]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 38) circuit) = _ ∧
      (rules.runSchedule (schedule.take 38) circuit).overflow = false
    rw [state_run_38]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 39) circuit) = _ ∧
      (rules.runSchedule (schedule.take 39) circuit).overflow = false
    rw [state_run_39]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 40) circuit) = _ ∧
      (rules.runSchedule (schedule.take 40) circuit).overflow = false
    rw [state_run_40]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 41) circuit) = _ ∧
      (rules.runSchedule (schedule.take 41) circuit).overflow = false
    rw [state_run_41]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 42) circuit) = _ ∧
      (rules.runSchedule (schedule.take 42) circuit).overflow = false
    rw [state_run_42]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 43) circuit) = _ ∧
      (rules.runSchedule (schedule.take 43) circuit).overflow = false
    rw [state_run_43]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 44) circuit) = _ ∧
      (rules.runSchedule (schedule.take 44) circuit).overflow = false
    rw [state_run_44]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 45) circuit) = _ ∧
      (rules.runSchedule (schedule.take 45) circuit).overflow = false
    rw [state_run_45]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 46) circuit) = _ ∧
      (rules.runSchedule (schedule.take 46) circuit).overflow = false
    rw [state_run_46]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 47) circuit) = _ ∧
      (rules.runSchedule (schedule.take 47) circuit).overflow = false
    rw [state_run_47]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 48) circuit) = _ ∧
      (rules.runSchedule (schedule.take 48) circuit).overflow = false
    rw [state_run_48]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 49) circuit) = _ ∧
      (rules.runSchedule (schedule.take 49) circuit).overflow = false
    rw [state_run_49]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 50) circuit) = _ ∧
      (rules.runSchedule (schedule.take 50) circuit).overflow = false
    rw [state_run_50]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 51) circuit) = _ ∧
      (rules.runSchedule (schedule.take 51) circuit).overflow = false
    rw [state_run_51]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 52) circuit) = _ ∧
      (rules.runSchedule (schedule.take 52) circuit).overflow = false
    rw [state_run_52]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 53) circuit) = _ ∧
      (rules.runSchedule (schedule.take 53) circuit).overflow = false
    rw [state_run_53]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 54) circuit) = _ ∧
      (rules.runSchedule (schedule.take 54) circuit).overflow = false
    rw [state_run_54]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 55) circuit) = _ ∧
      (rules.runSchedule (schedule.take 55) circuit).overflow = false
    rw [state_run_55]
    circuit_decide
  · change counts (rules.runSchedule (schedule.take 56) circuit) = _ ∧
      (rules.runSchedule (schedule.take 56) circuit).overflow = false
    rw [state_run_56]
    circuit_decide

assert_standard_axioms period

/-- **The item goes round for ever, one hopper every 7 game ticks.** `n` game ticks after game
tick 29 it is in the second hopper if `n % 28 < 7`, in the third if `7 ≤ n % 28 < 14`, in the
fourth if `14 ≤ n % 28 < 21`, and in the first otherwise. -/
theorem counts_for_ever (n : ℕ) :
    counts (rules.steps n (rules.runSchedule (schedule.take 29) circuit)) = place (n % 28) := by
  rw [level_for_ever, counts_shiftStamped]
  exact (period (n % 28) (Nat.mod_lt n (by decide))).1

assert_standard_axioms counts_for_ever

/-- **The ring never reaches a bound of the model.** -/
theorem overflow_for_ever (n : ℕ) :
    (rules.steps n (rules.runSchedule (schedule.take 29) circuit)).overflow = false := by
  rw [level_for_ever, Level.overflow_shiftStamped]
  exact (period (n % 28) (Nat.mod_lt n (by decide))).2

assert_standard_axioms overflow_for_ever

end Redstone.Theorems.Hopper.ForeverRing
