import Redstone.Props.Theorems.Pulse.Trace

/-!
# A torch that burns out and restarts: the whole burn-out cycle

A redstone torch whose signal comes back to its own block four game ticks later, through one
repeater. The torch flashes with a period of eight game ticks, which is too fast: a torch that
goes out eight times within sixty game ticks burns out. The eighth time it goes out it asks
for a tick 160 game ticks later (`RESTART_DELAY`), stays dark until then, lights again, and
the whole thing starts over. The period of the circuit is 220 game ticks.

```
y = 1, seen from above, x to the right
z = 0:  B  t        B: stone   t: the torch, on the east side of B
z = 1:  d  v        v: repeater, delay 1, reading the torch and pointing south
z = 2:  d  #        #: stone   d: redstone dust
    x = 0 … 1       on a stone floor
```

The torch is read by the repeater; the repeater powers the stone block south of it; the dust
beside that block takes its power and leads it north into the block `B`, which puts the torch
out. This is the clock "a torch and one repeater, joined by dust" that
`Redstone/Props/Theorems/Clock/Overview.lean` used to list as not yet proved, the one in which the
restart tick fires. In
`RapidClock.lean` the torch powers its own block through dust alone: there the tick that puts
the torch out is followed at once by a neighbour update, which schedules the next tick before
the restart tick is asked for, so the restart tick is never scheduled. Here the next neighbour
update comes two game ticks later, and the restart tick is in the queue by then.

The level is loaded raw without the torch, at rest (`circuit_quiescent`); the torch is placed
before game tick 1 (`Level.setBlock`), which is what starts the clock. What is proved, for the
221 game ticks that follow:

* `flashes`: whether the torch is lit after each of the game ticks 1 to 60. It is lit after the
  first three (it is placed lit), and then out for four game ticks and lit for four, seven
  times; in game tick 60 it goes out for the eighth time.
* `burns_out`: after game tick 60 the list of recent switch-offs of the torch has eight entries
  (the game ticks 4, 12, ..., 60), and exactly one tick is scheduled for the torch, 160 game
  ticks ahead: the restart.
* `dark`: the torch is out after each of the game ticks 60 to 219, 160 game ticks.
* `loop_empty`: the loop runs empty meanwhile. The repeater and the dust are still on after the
  game ticks 60 and 61, and off after each of the game ticks 62 to 219.
* `restarts`: in game tick 220 the restart tick fires and the torch is lit again; by then the
  switch-offs of the first round are older than sixty game ticks and are forgotten.
* `cycle`: 220 game ticks take the level after game tick 1 to itself, moved on in time by 220
  game ticks, with 145 more ticks scheduled: every block, every scheduled tick,
  the list of switch-offs and the random number generator. This is a cycle certificate: it says
  that the level repeats once. That it repeats for ever is `ForeverTorchBurnout.lean`.

Whether the real server burns the torch out in the same game tick was not recorded for this
layout; the burn-out of a single torch is covered by the recorded scenarios of the torch.
-/

set_option Elab.async false

namespace Redstone.Theorems.Clock.TorchBurnout

open Redstone.Theorems.Pulse

/-- The position of the torch. -/
def torch : Pos := ⟨1, 1, 0⟩

/-- The position of the repeater that reads the torch. -/
def repeater : Pos := ⟨1, 1, 1⟩

/-- The dust that powers the block of the torch. -/
def dust : Pos := ⟨0, 1, 1⟩

/-- The torch, lit, on the east side of its block. -/
def torchBlock : Block := .redstoneWallTorch ⟨.east, true⟩

/-- The loop without the torch, at rest. -/
def circuit : Level :=
  .ofCells [
    (⟨0, 0, 1⟩, .plain .stone),
    (⟨1, 0, 1⟩, .plain .stone),
    (⟨0, 0, 2⟩, .plain .stone),
    (⟨0, 1, 0⟩, .plain .stone),
    (⟨0, 1, 1⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
    (⟨1, 1, 1⟩, blk% "minecraft:repeater[delay=1,facing=north,locked=false,powered=false]"),
    (⟨0, 1, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
    (⟨1, 1, 2⟩, .plain .stone)]

/-- Is the torch lit? -/
def lit (l : Level) : Option Bool := torchLit l torch

/-- Is the repeater on, and the power of the dust next to the block of the torch. -/
def loop (l : Level) : Option (Bool × ℕ) := do
  return (← repeaterOn l repeater, ← l.dustPower dust)

/-- The scheduled ticks: where, and in how many game ticks. -/
def waiting (l : Level) : List (Pos × ℕ) := l.pending.map fun t => (t.1, t.2.2.1)

/-- The torch is placed before game tick 1; 221 game ticks. -/
def schedule : Schedule := .first [.set torch torchBlock] 221

checkpoints state := schedule from circuit

/-- Without the torch the loop is at rest. -/
theorem circuit_quiescent : circuit.Quiescent := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Eight flashes.** Whether the torch is lit after each of the game ticks 1 to 60. -/
theorem flashes :
    after lit schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
      20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42,
      43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] =
        List.replicate 3 (some true) ++ List.replicate 4 (some false) ++
          List.replicate 4 (some true) ++ List.replicate 4 (some false) ++
          List.replicate 4 (some true) ++ List.replicate 4 (some false) ++
          List.replicate 4 (some true) ++ List.replicate 4 (some false) ++
          List.replicate 4 (some true) ++ List.replicate 4 (some false) ++
          List.replicate 4 (some true) ++ List.replicate 4 (some false) ++
          List.replicate 4 (some true) ++ List.replicate 4 (some false) ++
          List.replicate 4 (some true) ++ [some false] := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 60
  circuit_decide

assert_standard_axioms flashes

/-- **The torch burns out in game tick 60.** The level remembers eight switch-offs of the torch,
and the ticks that are scheduled then are: the restart of the torch, 160 game ticks ahead, and
the tick of the repeater, which has just lost its input. -/
theorem burns_out :
    (rules.runSchedule (schedule.take 60) circuit).recentTorchToggles.length = 8 ∧
      (rules.runSchedule (schedule.take 60) circuit).recentTorchToggles.map (·.2) =
        [4, 12, 20, 28, 36, 44, 52, 60] ∧
      waiting (rules.runSchedule (schedule.take 60) circuit) =
        [({ x := 1, y := 1, z := 1 }, 2), ({ x := 1, y := 1, z := 0 }, 160)] ∧
      (rules.runSchedule (schedule.take 60) circuit).overflow = false := by
  rw [state_run_60]
  circuit_decide

assert_standard_axioms burns_out

/-- **Dark for 160 game ticks.** The torch is out after each of the game ticks 60 to 219. -/
theorem dark :
    after lit schedule circuit [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76,
      77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
      100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117,
      118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135,
      136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
      154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171,
      172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189,
      190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207,
      208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219] =
        List.replicate 160 (some false) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 60 219
  circuit_decide

assert_standard_axioms dark

/-- **The loop runs empty.** The repeater and the dust after each of the game ticks 58 to
219: the last round of the signal, and nothing after it. -/
theorem loop_empty :
    after loop schedule circuit [58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73,
      74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96,
      97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115,
      116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133,
      134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151,
      152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169,
      170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187,
      188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205,
      206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219] =
        List.replicate 4 (some (true, 14)) ++ List.replicate 158 (some (false, 0)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 58 219
  circuit_decide

assert_standard_axioms loop_empty

/-- **The restart.** In game tick 220 the torch is lit again, the list of its switch-offs is
empty, and the only tick scheduled is that of the repeater, which has an input again. -/
theorem restarts :
    after lit schedule circuit [219, 220, 221] = [some false, some true, some true] ∧
      (rules.runSchedule (schedule.take 220) circuit).recentTorchToggles = [] ∧
      waiting (rules.runSchedule (schedule.take 220) circuit) =
        [({ x := 1, y := 1, z := 1 }, 2)] ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_219, state_run_220, state_run_221, state_run]
  circuit_decide

assert_standard_axioms restarts

/-- **The burn-out cycle.** 220 game ticks take the level after game tick 1 to itself, moved on
in time by 220 game ticks. This is a cycle certificate: one period. -/
theorem cycle :
    rules.Cycle (rules.runSchedule (schedule.take 1) circuit) 220
      145 := by
  rw [state_run_1]
  exact (Rules.steps_of_runs (k := 1) (m := 220) state_run_1 state_run_221
    (by circuit_decide)).trans (Level.eq_of_beqBlocks (by circuit_decide))

assert_standard_axioms cycle

end Redstone.Theorems.Clock.TorchBurnout
