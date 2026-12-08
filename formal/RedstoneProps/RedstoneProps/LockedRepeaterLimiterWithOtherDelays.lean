import RedstoneProps.LockedRepeaterLimitsPulse

/-!
# The locked-repeater pulse limiter with other delays

The limiter of `formal/RedstoneProps/RedstoneProps/LockedRepeaterLimitsPulse.lean` (the layout and
the way it works are explained there), which is proved for the delay 1 of all three repeaters. Here
one repeater at a time has the delay 2:

* `slowDelay`: the delaying repeater `D` has the delay 2;
* `slowOutput`: the output repeater `O` has the delay 2.

The positions, the observation (lever, torch, `D`, `K`, is `O` locked, is `O` on) and the named
states are those of `LockLimiter.lean`. The clock is explained in
`formal/RedstoneProps/RedstoneProps/ButtonGivesFixedLengthPulse/Trace.lean`. What is proved, for an
input that stays on for at least twelve (`slowDelay`) or sixteen (`slowOutput`) game ticks, and for
shorter ones:

| limiter | input | output |
|---|---|---|
| `slowDelay` | long (`delay_long`) | one pulse of two game ticks, from time 6 to time 8 |
| `slowDelay` | six game ticks (`delay_six`) | the same pulse |
| `slowDelay` | four game ticks (`delay_four_jams`) | `O` goes on and is locked on |
| `slowOutput` | long (`output_long`) | one pulse of four game ticks, from time 8 to time 12 |
| `slowOutput` | six game ticks (`output_six_jams`) | `O` goes on and is locked on |
| `slowOutput` | four game ticks (`output_four`) | no pulse |

A limiter that is locked on stays so for ever (`delay_jammed_for_ever`,
`output_jammed_for_ever`). The pulse of `slowDelay` is that of the limiter with the delay 1.

So a slower delaying repeater changes nothing in the pulse, and a slower output repeater makes
the pulse as long as its own delay and starts it one redstone tick later. Both keep the
weakness of the design: an input that ends just as the output repeater is on leaves it locked
on. With the slower output repeater the window in which that happens moves from four to six
game ticks of input (and to eight: compiled code says so, and it is not proved here).

Not proved: the other combinations of delays, and a variant that does not jam.

The levels are loaded raw and are at rest (`quiescent`); the runs that do not jam end in
exactly their blocks.
-/

set_option Elab.async false

namespace Redstone.Theorems.Pulse.LockLimiterDelays

open LockLimiter (lever observe armed jammed)

/-- The limiter whose delaying repeater has the delay 2, at rest with the lever off. -/
def slowDelay : Level :=
  .ofCells [
    (⟨-1, 0, 0⟩, .plain .stone),
    (⟨0, 0, 0⟩, .plain .stone),
    (⟨-1, 0, 1⟩, .plain .stone),
    (⟨0, 0, 1⟩, .plain .stone),
    (⟨-1, 0, 2⟩, .plain .stone),
    (⟨0, 0, 2⟩, .plain .stone),
    (⟨0, 0, 3⟩, .plain .stone),
    (⟨-1, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=side,west=none]"),
    (⟨0, 1, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=true,powered=false]"),
    (⟨-1, 1, 1⟩, blk% "minecraft:repeater[delay=2,facing=south,locked=false,powered=true]"),
    (⟨0, 1, 1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
    (⟨-1, 1, 2⟩,
      blk% "minecraft:redstone_wire[east=side,north=side,power=15,south=none,west=none]"),
    (⟨0, 1, 2⟩, blk% "minecraft:redstone_wall_torch[facing=north,lit=true]"),
    (⟨0, 1, 3⟩, .plain .stone),
    (⟨0, 2, 3⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]")]

/-- The limiter whose output repeater has the delay 2, at rest with the lever off. -/
def slowOutput : Level :=
  .ofCells [
    (⟨-1, 0, 0⟩, .plain .stone),
    (⟨0, 0, 0⟩, .plain .stone),
    (⟨-1, 0, 1⟩, .plain .stone),
    (⟨0, 0, 1⟩, .plain .stone),
    (⟨-1, 0, 2⟩, .plain .stone),
    (⟨0, 0, 2⟩, .plain .stone),
    (⟨0, 0, 3⟩, .plain .stone),
    (⟨-1, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=side,west=none]"),
    (⟨0, 1, 0⟩, blk% "minecraft:repeater[delay=2,facing=west,locked=true,powered=false]"),
    (⟨-1, 1, 1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
    (⟨0, 1, 1⟩, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
    (⟨-1, 1, 2⟩,
      blk% "minecraft:redstone_wire[east=side,north=side,power=15,south=none,west=none]"),
    (⟨0, 1, 2⟩, blk% "minecraft:redstone_wall_torch[facing=north,lit=true]"),
    (⟨0, 1, 3⟩, .plain .stone),
    (⟨0, 2, 3⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]")]

/-- The lever is switched on before game tick 1 and off before game tick 13; 24 game ticks. -/
def long : Schedule := .first [.use lever .up] 12 ++ Schedule.first [.use lever .up] 12

/-- The lever is switched on before game tick 1 and off before game tick 17; 28 game ticks. -/
def longer : Schedule := .first [.use lever .up] 16 ++ Schedule.first [.use lever .up] 12

/-- The lever is on for six game ticks; 18 game ticks. -/
def six : Schedule := .first [.use lever .up] 6 ++ Schedule.first [.use lever .up] 12

/-- The lever is on for four game ticks; 14 game ticks. -/
def four : Schedule := .first [.use lever .up] 4 ++ Schedule.first [.use lever .up] 10

checkpoints dLong := long from slowDelay
checkpoints dSix := six from slowDelay
checkpoints dFour := four from slowDelay
checkpoints oLong := longer from slowOutput
checkpoints oSix := six from slowOutput
checkpoints oFour := four from slowOutput

/-- Before the lever is used both limiters are at rest and armed. -/
theorem quiescent :
    slowDelay.Quiescent ∧ observe slowDelay = armed ∧ slowOutput.Quiescent ∧
      observe slowOutput = armed := by
  circuit_decide

assert_standard_axioms quiescent

/-- **The delaying repeater at delay 2, a long input.** What is observed after each of the 24
game ticks; the lever is switched on before game tick 1 and off before game tick 13. The output
repeater is on after the game ticks 6 and 7 only; in the end the level is at rest with the
blocks it started with. -/
theorem delay_long :
    after observe long slowDelay [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20, 21, 22, 23, 24] =
        [some (true, true, true, true, true, false), some (true, false, true, true, true, false),
          some (true, false, true, true, true, false),
          some (true, false, true, false, false, false),
          some (true, false, true, false, false, false),
          some (true, false, false, false, false, true),
          some (true, false, false, false, false, true)] ++
          List.replicate 5 (some (true, false, false, false, false, false)) ++
          [some (false, false, false, false, false, false),
            some (false, true, false, false, false, false),
            some (false, true, false, false, false, false),
            some (false, true, false, true, true, false),
            some (false, true, false, true, true, false)] ++
          List.replicate 7 (some (false, true, true, true, true, false)) ∧
      (rules.runSchedule long slowDelay).world = slowDelay.world ∧
      (rules.runSchedule long slowDelay).Quiescent ∧
      (rules.runSchedule long slowDelay).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs dLong 1 24
  rw [dLong_run]
  circuit_decide

assert_standard_axioms delay_long

/-- **The delaying repeater at delay 2, an input of six game ticks**: the same pulse, and the
level comes back to the blocks it started with. -/
theorem delay_six :
    after observe six slowDelay [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] =
        [some (true, true, true, true, true, false), some (true, false, true, true, true, false),
          some (true, false, true, true, true, false),
          some (true, false, true, false, false, false),
          some (true, false, true, false, false, false),
          some (true, false, false, false, false, true),
          some (false, false, false, false, false, true),
          some (false, true, false, false, false, false),
          some (false, true, false, false, false, false),
          some (false, true, false, true, true, false),
          some (false, true, false, true, true, false)] ++
          List.replicate 7 (some (false, true, true, true, true, false)) ∧
      (rules.runSchedule six slowDelay).world = slowDelay.world ∧
      (rules.runSchedule six slowDelay).Quiescent ∧
      (rules.runSchedule six slowDelay).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs dSix 1 18
  rw [dSix_run]
  circuit_decide

assert_standard_axioms delay_six

/-- **The delaying repeater at delay 2, an input of four game ticks: the limiter jams.** The
output repeater goes on and is locked while it is on; the level is at rest in that state. -/
theorem delay_four_jams :
    after observe four slowDelay [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] =
        [some (true, true, true, true, true, false), some (true, false, true, true, true, false),
          some (true, false, true, true, true, false),
          some (true, false, true, false, false, false),
          some (false, false, true, false, false, false),
          some (false, true, false, false, false, true),
          some (false, true, false, false, false, true),
          some (false, true, false, true, true, true),
          some (false, true, false, true, true, true)] ++
          List.replicate 5 (some (false, true, true, true, true, true)) ∧
      observe (rules.runSchedule four slowDelay) = jammed ∧
      (rules.runSchedule four slowDelay).Quiescent ∧
      (rules.runSchedule four slowDelay).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs dFour 1 14
  rw [dFour_run]
  circuit_decide

assert_standard_axioms delay_four_jams

/-- **The jam of `slowDelay` is for ever**: the output repeater stays on, locked, with the
lever off. -/
theorem delay_jammed_for_ever (n : ℕ) :
    observe (rules.steps n (rules.runSchedule four slowDelay)) = jammed ∧
      (rules.steps n (rules.runSchedule four slowDelay)).overflow = false := by
  rw [dFour_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, leverOn, torchLit, repeaterOn, repeaterLocked, Level.blockAt_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms delay_jammed_for_ever

/-- **The output repeater at delay 2, a long input: one pulse of four game ticks.** What is
observed after each of the 28 game ticks; the lever is switched on before game tick 1 and off
before game tick 17. The output repeater is on after the game ticks 8 to 11 only; in the end the
level is at rest with the blocks it started with. -/
theorem output_long :
    after observe longer slowOutput [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20, 21, 22, 23, 24, 25, 26, 27, 28] =
        [some (true, true, true, true, true, false), some (true, false, true, true, true, false),
          some (true, false, true, true, true, false)] ++
          List.replicate 4 (some (true, false, false, false, false, false)) ++
          List.replicate 4 (some (true, false, false, false, false, true)) ++
          List.replicate 5 (some (true, false, false, false, false, false)) ++
          [some (false, false, false, false, false, false),
            some (false, true, false, false, false, false),
            some (false, true, false, false, false, false)] ++
          List.replicate 9 (some (false, true, true, true, true, false)) ∧
      (rules.runSchedule longer slowOutput).world = slowOutput.world ∧
      (rules.runSchedule longer slowOutput).Quiescent ∧
      (rules.runSchedule longer slowOutput).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs oLong 1 28
  rw [oLong_run]
  circuit_decide

assert_standard_axioms output_long

/-- **The output repeater at delay 2, an input of six game ticks: the limiter jams.** The
output repeater goes on and is locked while it is on; the level is at rest in that state. -/
theorem output_six_jams :
    after observe six slowOutput [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] =
        [some (true, true, true, true, true, false), some (true, false, true, true, true, false),
          some (true, false, true, true, true, false)] ++
          List.replicate 3 (some (true, false, false, false, false, false)) ++
          [some (false, false, false, false, false, false),
            some (false, true, false, false, false, true),
            some (false, true, false, false, false, true)] ++
          List.replicate 9 (some (false, true, true, true, true, true)) ∧
      observe (rules.runSchedule six slowOutput) = jammed ∧
      (rules.runSchedule six slowOutput).Quiescent ∧
      (rules.runSchedule six slowOutput).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs oSix 1 18
  rw [oSix_run]
  circuit_decide

assert_standard_axioms output_six_jams

/-- **The jam of `slowOutput` is for ever.** -/
theorem output_jammed_for_ever (n : ℕ) :
    observe (rules.steps n (rules.runSchedule six slowOutput)) = jammed ∧
      (rules.steps n (rules.runSchedule six slowOutput)).overflow = false := by
  rw [oSix_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, leverOn, torchLit, repeaterOn, repeaterLocked, Level.blockAt_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms output_jammed_for_ever

/-- **The output repeater at delay 2, an input of four game ticks: no pulse.** The output
repeater never goes on, and the level comes back to the blocks it started with. -/
theorem output_four :
    after observe four slowOutput [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] =
        [some (true, true, true, true, true, false), some (true, false, true, true, true, false),
          some (true, false, true, true, true, false),
          some (true, false, false, false, false, false),
          some (false, false, false, false, false, false),
          some (false, true, false, false, false, false),
          some (false, true, false, false, false, false)] ++
          List.replicate 7 (some (false, true, true, true, true, false)) ∧
      (rules.runSchedule four slowOutput).world = slowOutput.world ∧
      (rules.runSchedule four slowOutput).Quiescent ∧
      (rules.runSchedule four slowOutput).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs oFour 1 14
  rw [oFour_run]
  circuit_decide

assert_standard_axioms output_four

end Redstone.Theorems.Pulse.LockLimiterDelays
