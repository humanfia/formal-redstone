import RedstoneProps.PistonTFlipFlopToggles
import RedstoneProps.ShiftInvariance

/-!
# The piston T flip-flop toggles on every pulse, for ever

`formal/RedstoneProps/RedstoneProps/PistonTFlipFlopToggles.lean` has the circuit (a lever watched by
an observer, whose pulse makes a sticky piston drop or fetch a block of redstone next to a lamp) and
what it does in four uses of the lever, 12 game ticks apart: each moves the block to the other cell,
and after the four the blocks are those the circuit started with, at rest
(`PistonTFF.back_to_start`). This file adds that the same happens at every later use.

* `round`: the four uses take the circuit as built to **itself, moved on in time** by 48 game
  ticks, with 10 more ticks scheduled, **up to the state of the random number generator**:
  every other field of the level is the same.
* `every_round`: for every number `k` of rounds of four uses and every `j`, the whole level
  `j` game ticks into the round after those `k` is the level `j` game ticks into the first
  round, moved on in time, with some state of the random number generator.
* `toggles_for_ever`: so after any number of rounds, each of the next four uses moves the
  block of redstone to the other cell and switches the lamp; the model reaches no bound.

It follows from `round` because a run with inputs commutes with the time shift on the levels
of this circuit whatever the state of the random number generator, up to that state
(`ShiftInvariant.runSchedule_cycleUpToRandom` in
`formal/RedstoneProps/RedstoneProps/ShiftInvariance.lean`): stone, the lever, the observer, the
block of redstone, the lamp and the three blocks of a piston, with the block entities of the blocks
it is moving, are all in the class that theorem is about (`calm`), and using a block with an empty
hand is an input it covers (`inputs`).

**What "up to the random number generator" leaves open.** Every stroke of the piston draws a
number from the level's random number generator for the pitch of its sound, so the state of
the generator after a later round is not that of the first, and nothing is said about it.
Nothing else in the level depends on it.

What this is about is the schedule of `PistonTFF`: a use of the lever every 12 game ticks.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.ForeverPistonTFF

open PistonTFF

/-- The circuit as built is in the class of levels on which a run with inputs commutes with
the time shift up to the random number generator. -/
theorem calm : ShiftInvariant.Calm circuit := ShiftInvariant.Calm.of_calm (by circuit_decide)

assert_standard_axioms calm

/-- The four uses of the lever are inputs the commutation covers. -/
theorem inputs : ShiftInvariant.scheduleOK schedule = true := by circuit_decide

assert_standard_axioms inputs

/-- **One round.** The four uses of the lever take the circuit as built to itself, moved on in
time by 48 game ticks, with 10 more ticks scheduled, up to the state of the random number
generator. -/
theorem round : ∃ g, rules.runSchedule schedule circuit = (circuit.shift 48 10).withRandom g := by
  rw [state_run]
  exact ⟨state_48.random, Level.eq_of_beqBlocks (by circuit_decide)⟩

assert_standard_axioms round

/-- **Every round is the first round, up to the random number generator.** After `k` rounds of
four uses of the lever, the level `j` game ticks into the next round is the level `j` game
ticks into the first, moved on in time by the rounds that have passed, with some state of the
random number generator. -/
theorem every_round (k j : ℕ) :
    ∃ g, rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take j) circuit =
      ((rules.runSchedule (schedule.take j) circuit).shift (k * 48) (k * 10)).withRandom g :=
  ShiftInvariant.runSchedule_cycleUpToRandom inputs calm round k
    (ShiftInvariant.scheduleOK_take inputs j)

assert_standard_axioms every_round

/-- The observed cells of a level moved on in time, with another state of the generator. -/
theorem blocksAt_moved (l : Level) (dt dc : ℕ) (g : JavaRandom) (ps : List Pos) :
    ((l.shift dt dc).withRandom g).blocksAt ps = l.blocksAt ps := rfl

assert_standard_axioms blocksAt_moved

/-- Whether a level moved on in time, with another state of the generator, has reached a
bound. -/
theorem overflow_moved (l : Level) (dt dc : ℕ) (g : JavaRandom) :
    ((l.shift dt dc).withRandom g).overflow = l.overflow := rfl

assert_standard_axioms overflow_moved

/-- **Every pulse toggles, for ever.** After any number `k` of rounds of four uses of the
lever: twelve game ticks after the first and the third use of the next round the piston is
retracted, the block of redstone is in the far cell and the lamp is lit; twelve game ticks
after the second and the fourth it is in the near cell and the lamp is dark; and at each of
these four game ticks the model has reached no bound. -/
theorem toggles_for_ever (k : ℕ) :
    (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 12)
        circuit).blocksAt [piston, near, far, lamp] =
        [retracted, .AIR, redstoneBlock, .redstoneLamp ⟨true⟩] ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 24)
        circuit).blocksAt [piston, near, far, lamp] =
        [retracted, redstoneBlock, .AIR, .redstoneLamp ⟨false⟩] ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 36)
        circuit).blocksAt [piston, near, far, lamp] =
        [retracted, .AIR, redstoneBlock, .redstoneLamp ⟨true⟩] ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 48)
        circuit).blocksAt [piston, near, far, lamp] =
        [retracted, redstoneBlock, .AIR, .redstoneLamp ⟨false⟩] ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 12)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 24)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 36)
        circuit).overflow = false ∧
      (rules.runSchedule ((List.replicate k schedule).flatten ++ schedule.take 48)
        circuit).overflow = false := by
  obtain ⟨g₁, h₁⟩ := every_round k 12
  obtain ⟨g₂, h₂⟩ := every_round k 24
  obtain ⟨g₃, h₃⟩ := every_round k 36
  obtain ⟨g₄, h₄⟩ := every_round k 48
  rw [h₁, h₂, h₃, h₄, blocksAt_moved, blocksAt_moved, blocksAt_moved, blocksAt_moved,
    overflow_moved, overflow_moved, overflow_moved, overflow_moved, state_run_12, state_run_24,
    state_run_36, state_run_48]
  circuit_decide

assert_standard_axioms toggles_for_ever

end Redstone.Theorems.Memory.ForeverPistonTFF
