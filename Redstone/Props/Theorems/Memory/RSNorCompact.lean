import Redstone.Props.Theorems.Pulse.Trace

/-!
# The compact RS-NOR latch: two torches and two repeaters, no dust

Two stone blocks, each with a redstone torch on its side, and each torch read by a repeater that
points into the other block. A lit torch keeps the other block powered, and so keeps the other
torch out: the two torches are never both lit at rest, and which one is lit is the bit.

```
y = 1, seen from above, x to the right        y = 2: the levers, on top of the two blocks
z = 0:  n  >  R                               z = 0:  .  .  r
z = 1:  S  <  q                               z = 1:  s  .  .
    x = 1 … 3                                     x = 1 … 3

S, R: stone blocks; the set lever `s` is on `S`, the reset lever `r` on `R`
n: torch on the north side of `S` (the output `not Q`)   >: repeater, delay 1, pointing east
q: torch on the south side of `R` (the output `Q`)       <: repeater, delay 1, pointing west
The repeaters stand on stone.
```

Powering `S` puts `n` out; two game ticks later the upper repeater goes off and `R` loses its
power; two game ticks later `q` is lit; two game ticks later the lower repeater is on and holds
`S` powered. The loop takes eight game ticks.

**Why there are repeaters.** A latch of two torches needs each torch to power the block of the
other. A torch powers only the block above it, so two torches cannot power each other's blocks
directly: following "the block of torch 2 is above torch 1" and back, one comes out two blocks
above where one started. With dust, the two pieces that carry the signals sideways lie next to
each other in a layout this small, and join. So the latch without a line of dust that
`Redstone/Props/Theorems/Memory/Index.lean` asked for has two repeaters in the place of the dust;
the arrangement is this file's own, and `RSNorLatch.lean` is the classic one with the dust line.

What is proved, about the real rules of the model. `Q` and `not Q` are the lights of the two
torches; a *pulse* is a lever switched on and, ten game ticks later, off again.

* `circuit_quiescent`: the level as built is at rest with `Q` off.
* `transitions`: a reset pulse on the latch at 0 leaves it at 0; a set pulse takes it to 1; a
  second set pulse leaves it at 1; a reset pulse takes it back to 0. After each pulse the level
  is at rest, and after the four of them the blocks are those of the start.
* `set_trace`, `reset_trace`: the two torches after every game tick of the pulse that sets and
  of the pulse that resets. `Q` is lit in the sixth game tick after the set lever; `not Q` is
  lit in the sixth game tick after the reset lever; in between both torches are out for four
  game ticks.
* `holds_one`, `holds_zero`: between pulses the bit stays for ever.
* `both_on`: with both levers on both torches are out, at rest.
* `release_together_oscillates`, `release_together_dark`, `release_together_again`: when both
  levers are switched off in the same game tick,
    the latch does not fall into a state. Both torches light, put each other out, and
  light again, eight game ticks for a round, until both have gone out eight times within sixty
  game ticks and burn out together; 160 game ticks later both restart, and it begins again: a
  clock with a period of 220 game ticks in the two torches, proved here for the first 300 game
  ticks. (Compiled code says that the level itself repeats after 440 game ticks, two such
  rounds, because in every second round the two torches are ticked in the other order; no
  cycle certificate is proved here.)
* `short_pulse_oscillates`, `short_pulse_settles`: a set pulse of four game ticks ends before
  the loop has closed and starts the same oscillation. This time the torch `not Q` has gone out
  once more than the torch `Q`, so it burns out one round earlier, and the torch `Q` then holds
  it out: the latch falls to 1 after 62 game ticks, and is at rest when the restart tick of
  `not Q` has come and gone, after game tick 218.
* `release_set_first`, `release_reset_first`: when both levers are on and one is switched off
  ten game ticks before the other, the lever that stays on longer wins.

The level is loaded raw in the state with `Q` off; `transitions` shows it is a state the latch
reaches.
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.RSNorCompact

open Redstone.Theorems.Pulse

/-- The set lever, on top of the block `S`. -/
def setLever : Pos := ⟨1, 2, 1⟩

/-- The reset lever, on top of the block `R`. -/
def resetLever : Pos := ⟨3, 2, 0⟩

/-- The torch on the block `S`: the output `not Q`. -/
def notQ : Pos := ⟨1, 1, 0⟩

/-- The torch on the block `R`: the output `Q`. -/
def q : Pos := ⟨3, 1, 1⟩

/-- The latch at 0: `not Q` is lit and holds the block `R` powered through its repeater. -/
def circuit : Level :=
  .ofCells [
    (⟨2, 0, 0⟩, .plain .stone),
    (⟨2, 0, 1⟩, .plain .stone),
    (⟨1, 1, 0⟩, blk% "minecraft:redstone_wall_torch[facing=north,lit=true]"),
    (⟨2, 1, 0⟩, blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=true]"),
    (⟨3, 1, 0⟩, .plain .stone),
    (⟨1, 1, 1⟩, .plain .stone),
    (⟨2, 1, 1⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
    (⟨3, 1, 1⟩, blk% "minecraft:redstone_wall_torch[facing=south,lit=false]"),
    (⟨3, 2, 0⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
    (⟨1, 2, 1⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]")]

/-- The bit and its complement: is the torch `Q` lit, is the torch `not Q` lit. -/
def outputs (l : Level) : Option (Bool × Bool) := do return (← torchLit l q, ← torchLit l notQ)

/-- A pulse of ten game ticks on a lever, and ten game ticks after it. -/
def pulse (p : Pos) : Schedule := .first [.use p .up] 10 ++ Schedule.first [.use p .up] 10

/-- Four pulses: reset, set, set, reset. 80 game ticks. -/
def schedule : Schedule := pulse resetLever ++ pulse setLever ++ pulse setLever ++ pulse resetLever

/-- Both levers on before game tick 1, both off before game tick 11; 300 game ticks. -/
def bothSchedule : Schedule :=
  .first [.use setLever .up, .use resetLever .up] 10 ++
    Schedule.first [.use setLever .up, .use resetLever .up] 290

/-- A set pulse of four game ticks; 220 game ticks. -/
def shortSchedule : Schedule :=
  .first [.use setLever .up] 4 ++ Schedule.first [.use setLever .up] 216

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- Both levers on; the set lever off ten game ticks later, the reset lever ten after that. -/
def setFirstSchedule : Schedule :=
  .first [.use setLever .up, .use resetLever .up] 10 ++ Schedule.first [.use setLever .up] 10 ++
    Schedule.first [.use resetLever .up] 10

/-- Both levers on; the reset lever off ten game ticks later, the set lever ten after that. -/
def resetFirstSchedule : Schedule :=
  .first [.use setLever .up, .use resetLever .up] 10 ++ Schedule.first [.use resetLever .up] 10 ++
    Schedule.first [.use setLever .up] 10

checkpoints state := schedule from circuit
checkpoints both := bothSchedule from circuit
checkpoints short := shortSchedule from circuit
checkpoints setFirst := setFirstSchedule from circuit
checkpoints resetFirst := resetFirstSchedule from circuit

/-- The latch as built is at rest, with `Q` off and `not Q` lit. -/
theorem circuit_quiescent : circuit.Quiescent ∧ outputs circuit = some (false, true) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The transition table.** Reset at 0: still 0. Set: 1. Set at 1: still 1. Reset: 0. The
outputs are read twenty game ticks after each lever was switched on, ten after it was switched
off; the level is at rest each time, and in the end it has the blocks it started with. -/
theorem transitions :
    after outputs schedule circuit [20, 40, 60, 80] =
        [some (false, true), some (true, false), some (true, false), some (false, true)] ∧
      (rules.runSchedule (schedule.take 20) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 40) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 60) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 80) circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_20, state_run_40, state_run_60, state_run_80, state_run]
  circuit_decide

assert_standard_axioms transitions

/-- **A reset pulse at 0 changes nothing**: the two torches after each of the game ticks 1 to
20. -/
theorem reset_at_zero_trace :
    after outputs schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
      19, 20] =
        List.replicate 20 (some (false, true)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 20
  circuit_decide

assert_standard_axioms reset_at_zero_trace

/-- **The pulse that sets**: the two torches after each of the game ticks 21 to 40. The set
lever is switched on before game tick 21 and off before game tick 31. -/
theorem set_trace :
    after outputs schedule circuit [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
      37, 38, 39, 40] =
        [some (false, true)] ++ List.replicate 4 (some (false, false)) ++
          List.replicate 15 (some (true, false)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 21 40
  circuit_decide

assert_standard_axioms set_trace

/-- **A set pulse at 1 changes nothing**: the two torches after each of the game ticks 41 to
60. -/
theorem set_at_one_trace :
    after outputs schedule circuit [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56,
      57, 58, 59, 60] =
        List.replicate 20 (some (true, false)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 41 60
  circuit_decide

assert_standard_axioms set_at_one_trace

/-- **The pulse that resets**: the two torches after each of the game ticks 61 to 80. The
reset lever is switched on before game tick 61 and off before game tick 71. -/
theorem reset_trace :
    after outputs schedule circuit [61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76,
      77, 78, 79, 80] =
        [some (true, false)] ++ List.replicate 4 (some (false, false)) ++
          List.replicate 15 (some (false, true)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 61 80
  circuit_decide

assert_standard_axioms reset_trace

/-- **The latch holds 1 for ever** once it is set and both levers are off. -/
theorem holds_one (n : ℕ) :
    (rules.steps n (rules.runSchedule (schedule.take 40) circuit)).blockAt q =
        .redstoneWallTorch ⟨.south, true⟩ ∧
      (rules.steps n (rules.runSchedule (schedule.take 40) circuit)).blockAt notQ =
        .redstoneWallTorch ⟨.north, false⟩ ∧
      (rules.steps n (rules.runSchedule (schedule.take 40) circuit)).overflow = false := by
  rw [state_run_40, rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.blockAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms holds_one

/-- **The latch holds 0 for ever** once it is reset and both levers are off. -/
theorem holds_zero (n : ℕ) :
    (rules.steps n (rules.runSchedule schedule circuit)).blockAt q =
        .redstoneWallTorch ⟨.south, false⟩ ∧
      (rules.steps n (rules.runSchedule schedule circuit)).blockAt notQ =
        .redstoneWallTorch ⟨.north, true⟩ ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.blockAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms holds_zero

/-- **Both levers on**: both torches are out, and the level is at rest. -/
theorem both_on :
    outputs (rules.runSchedule (bothSchedule.take 10) circuit) = some (false, false) ∧
      (rules.runSchedule (bothSchedule.take 10) circuit).Quiescent ∧
      (rules.runSchedule (bothSchedule.take 10) circuit).overflow = false := by
  rw [both_run_10]
  circuit_decide

assert_standard_axioms both_on

/-- **Both levers released in the same game tick: the latch oscillates and burns out.** The
levers are switched off before game tick 11. The two torches after each of the game ticks 11 to
75: eight flashes of four game ticks, both torches together, and then both out. -/
theorem release_together_oscillates :
    after outputs bothSchedule circuit [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
      26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
      49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
      72, 73, 74, 75] =
        [some (false, false)] ++ List.replicate 4 (some (true, true)) ++
          List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs both 11 75
  circuit_decide

assert_standard_axioms release_together_oscillates

/-- **Both torches stay out for 160 game ticks**: after each of the game ticks 72 to 231. -/
theorem release_together_dark :
    after outputs bothSchedule circuit [72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86,
      87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107,
      108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125,
      126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
      144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161,
      162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179,
      180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197,
      198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215,
      216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230,
      231] = List.replicate 160 (some (false, false)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs both 72 231
  circuit_decide

assert_standard_axioms release_together_dark

/-- **Both torches restart together, and it begins again**: the two torches after each of the
game ticks 231 to 300. -/
theorem release_together_again :
    after outputs bothSchedule circuit [231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242,
      243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260,
      261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278,
      279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296,
      297, 298, 299, 300] =
        [some (false, false)] ++ List.replicate 4 (some (true, true)) ++
          List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++ List.replicate 9 (some (false, false)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs both 231 300
  circuit_decide

assert_standard_axioms release_together_again

/-- **The whole run of 300 game ticks stays inside the model**: nothing the model cannot
represent happened while the latch oscillated, burnt out and restarted. -/
theorem release_together_overflow :
    (rules.runSchedule bothSchedule circuit).overflow = false := by
  rw [both_run]
  circuit_decide

assert_standard_axioms release_together_overflow

/-- **A set pulse of four game ticks starts the oscillation.** The set lever is switched on
before game tick 1 and off before game tick 5, when the torch `Q` is not yet lit. The two
torches after each of the game ticks 1 to 70: from game tick 62 on `Q` is lit alone. -/
theorem short_pulse_oscillates :
    after outputs shortSchedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
      18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
      41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63,
      64, 65, 66, 67, 68, 69, 70] =
        [some (false, true)] ++ List.replicate 4 (some (false, false)) ++
          List.replicate 4 (some (true, true)) ++
          List.replicate 4 (some (false, false)) ++ List.replicate 4 (some (true, true)) ++
          List.replicate 4 (some (false, false)) ++ List.replicate 4 (some (true, true)) ++
          List.replicate 4 (some (false, false)) ++ List.replicate 4 (some (true, true)) ++
          List.replicate 4 (some (false, false)) ++ List.replicate 4 (some (true, true)) ++
          List.replicate 4 (some (false, false)) ++ List.replicate 4 (some (true, true)) ++
          List.replicate 4 (some (false, false)) ++ List.replicate 4 (some (true, true)) ++
          List.replicate 4 (some (false, false)) ++ List.replicate 9 (some (true, false)) := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs short 1 70
  circuit_decide

assert_standard_axioms short_pulse_oscillates

/-- **After the short pulse the latch ends at 1.** The level is at rest from game tick 218 on
and not before, with `Q` lit, and stays so for ever. -/
theorem short_pulse_settles (n : ℕ) :
    after atRest shortSchedule circuit [217, 218] = [false, true] ∧
      outputs (rules.runSchedule shortSchedule circuit) = some (true, false) ∧
      (rules.steps n (rules.runSchedule shortSchedule circuit)).blockAt q =
        .redstoneWallTorch ⟨.south, true⟩ ∧
      (rules.steps n (rules.runSchedule shortSchedule circuit)).blockAt notQ =
        .redstoneWallTorch ⟨.north, false⟩ ∧
      (rules.steps n (rules.runSchedule shortSchedule circuit)).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [short_run_217, short_run_218, short_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.blockAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms short_pulse_settles

/-- **Both on, the set lever released first**: the reset lever, which stays on longer, wins. The
outputs ten game ticks after each of the three steps; the level is at rest in the end. -/
theorem release_set_first :
    after outputs setFirstSchedule circuit [10, 20, 30] =
        [some (false, false), some (false, true), some (false, true)] ∧
      (rules.runSchedule setFirstSchedule circuit).Quiescent ∧
      (rules.runSchedule setFirstSchedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [setFirst_run_10, setFirst_run_20, setFirst_run_30, setFirst_run]
  circuit_decide

assert_standard_axioms release_set_first

/-- **Both on, the reset lever released first**: the set lever wins. -/
theorem release_reset_first :
    after outputs resetFirstSchedule circuit [10, 20, 30] =
        [some (false, false), some (true, false), some (true, false)] ∧
      (rules.runSchedule resetFirstSchedule circuit).Quiescent ∧
      (rules.runSchedule resetFirstSchedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [resetFirst_run_10, resetFirst_run_20, resetFirst_run_30, resetFirst_run]
  circuit_decide

assert_standard_axioms release_reset_first

end Redstone.Theorems.Memory.RSNorCompact
