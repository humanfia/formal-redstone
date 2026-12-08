import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The locked-repeater pulse limiter

The repeater-locking pulse limiter: the falling-edge detector of
`formal/RedstoneProps/RedstoneProps/LockedRepeaterDetectsFallingEdge.lean` behind an inverter. The
lever powers a block with a redstone torch on its side; the torch is the input of the detector.
While the lever is off the torch is lit and the detector waits, its output repeater `O` locked in
the off state. Switching the lever on puts the torch out, which is a falling edge for the detector:
the lock is released, `O` switches on and, its input gone, off again after its own delay. So the
rising edge of the lever gives one pulse of one redstone tick however long the lever stays on, and
the falling edge gives nothing.

```
          x = -1   x = 0        y = 1, seen from above, x to the right, on a stone floor
z = 0:      d        O          d: redstone dust
z = 1:      D        K          D: repeater, delay 1, input south, output north (the delay)
z = 2:      d        T          K: repeater, delay 1, input south, output north into the side of O
z = 3:               B          O: repeater, delay 1, input west, output east (the output)
                                T: redstone wall torch on the north side of B, lit
                                B: stone, with the lever (the input) on top, at y = 2
```

The clock is explained in
`formal/RedstoneProps/RedstoneProps/ButtonGivesFixedLengthPulse/Trace.lean`. What is proved:

* **at rest, armed** (`circuit_quiescent`): the raw level is at rest, with the torch lit, both
  inner repeaters on and `O` locked, off.
* **one pulse of two game ticks on the rising edge** (`rising`): the lever is switched on at
  time 0; the torch goes out in game tick 2, the lock is released in game tick 4, `O` is on
  from time 6 to time 8, and the level is then at rest with the lever on. `O` stays off for as
  long as the lever stays on (`spent_for_ever`).
* **nothing on the falling edge** (`falling`): the lever is switched off at time 12; `O` is
  locked again in game tick 16 and never switches on; the level is at rest with the blocks it
  started with.
* **an input of six game ticks** (`six`) gives the same pulse, from time 6 to time 8, and the
  level comes back to the blocks it started with.
* **an input of two game ticks gives no pulse** (`two`): the torch is out for two game ticks,
  the lock is released in game tick 4, but `O` finds no input and stays off.
* **an input of four game ticks jams the limiter** (`four_jams`, `jammed_for_ever`): `O`
  switches on in game tick 6 as before, but the torch is lit again by then and the lock comes
  back in game tick 8, the game tick in which `O` would switch off. A lock freezes the state a
  repeater has, so `O` stays on, locked, for ever, with the lever off. This is the weakness of
  the design: it limits inputs of six game ticks and longer, and the comparator and torch
  limiters (`ComparatorLimiter.lean`, `Monostable.lean`) do not have it.

All of this is what the model computes. The layout was not recorded on the real server, so
the jam and the missing pulse of the short inputs, which depend on the order of the ticks
within one game tick, are not compared with it here.

The level is loaded raw and is at rest (`circuit_quiescent`); the runs of `falling`, `six` and
`two` end in exactly its blocks, so the raw state is one the circuit reaches.
-/

set_option Elab.async false

namespace Redstone.Theorems.Pulse.LockLimiter

/-- The position of the lever: the input. -/
def lever : Pos := ⟨0, 2, 3⟩

/-- The position of the torch that inverts the input. -/
def torch : Pos := ⟨0, 1, 2⟩

/-- The position of the repeater that delays the inverted input. -/
def delayer : Pos := ⟨-1, 1, 1⟩

/-- The position of the repeater that locks the output repeater. -/
def lock : Pos := ⟨0, 1, 1⟩

/-- The position of the output repeater. -/
def out : Pos := ⟨0, 1, 0⟩

/-- The 2×3 stone floor, the block under the block of the lever, and that block. -/
def floor : List (Pos × Block) :=
  ((List.range 2).flatMap fun x =>
    (List.range 3).map fun z => (⟨(x : ℤ) - 1, 0, z⟩, Block.plain .stone)) ++
  [(⟨0, 0, 3⟩, Block.plain .stone), (⟨0, 1, 3⟩, Block.plain .stone)]

/-- The limiter at rest with the lever off: the torch is lit, the two inner repeaters are on
and the output repeater is locked, off. -/
def circuit : Level :=
  .ofCells (floor ++ [
    (lever, .lever ⟨.floor, .north, false⟩),
    (torch, blk% "minecraft:redstone_wall_torch[facing=north,lit=true]"),
    (⟨-1, 1, 2⟩,
      blk% "minecraft:redstone_wire[east=side,north=side,power=15,south=none,west=none]"),
    (delayer, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
    (⟨-1, 1, 0⟩,
      blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=side,west=none]"),
    (lock, blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=true]"),
    (out, blk% "minecraft:repeater[delay=1,facing=west,locked=true,powered=false]")])

/-- The lever is switched on before game tick 1 and off before game tick 13; 24 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 12 ++ .first [.use lever .up] 12

/-- The lever is on for six game ticks; 18 game ticks. -/
def sixSchedule : Schedule := .first [.use lever .up] 6 ++ .first [.use lever .up] 12

/-- The lever is on for four game ticks; 14 game ticks. -/
def fourSchedule : Schedule := .first [.use lever .up] 4 ++ .first [.use lever .up] 10

/-- The lever is on for two game ticks; 10 game ticks. -/
def twoSchedule : Schedule := .first [.use lever .up] 2 ++ .first [.use lever .up] 8

checkpoints long := schedule from circuit
checkpoints six := sixSchedule from circuit
checkpoints four := fourSchedule from circuit
checkpoints two := twoSchedule from circuit

/-- What is observed: is the lever on, is the torch lit, is the delaying repeater on, is the
locking repeater on, is the output repeater locked, is the output repeater on. -/
def observe (l : Level) : Option (Bool × Bool × Bool × Bool × Bool × Bool) := do
  return (← leverOn l lever, ← torchLit l torch, ← repeaterOn l delayer, ← repeaterOn l lock,
    ← repeaterLocked l out, ← repeaterOn l out)

/-- The lever is off, the torch is lit, both inner repeaters are on and the output repeater is
locked, off: the state in which the limiter waits. -/
def armed : Option (Bool × Bool × Bool × Bool × Bool × Bool) :=
  some (false, true, true, true, true, false)

/-- The lever is on and nothing has followed yet: the first game tick. -/
def started : Option (Bool × Bool × Bool × Bool × Bool × Bool) :=
  some (true, true, true, true, true, false)

/-- The torch is out and the repeaters have not followed yet. -/
def torchOut : Option (Bool × Bool × Bool × Bool × Bool × Bool) :=
  some (true, false, true, true, true, false)

/-- The lever is on and everything else is off, the lock released: before and after the
pulse. -/
def spent : Option (Bool × Bool × Bool × Bool × Bool × Bool) :=
  some (true, false, false, false, false, false)

/-- The output repeater is on, alone, with the lever on: the pulse. -/
def pulse : Option (Bool × Bool × Bool × Bool × Bool × Bool) :=
  some (true, false, false, false, false, true)

/-- Everything is off. -/
def dark : Option (Bool × Bool × Bool × Bool × Bool × Bool) :=
  some (false, false, false, false, false, false)

/-- The lever is off and the torch is lit again; the repeaters have not followed yet. -/
def relit : Option (Bool × Bool × Bool × Bool × Bool × Bool) :=
  some (false, true, false, false, false, false)

/-- The output repeater is on and locked, with the lever off: the limiter is jammed. -/
def jammed : Option (Bool × Bool × Bool × Bool × Bool × Bool) :=
  some (false, true, true, true, true, true)

/-- Before the lever is used the limiter is at rest and armed. -/
theorem circuit_quiescent : circuit.Quiescent ∧ observe circuit = armed ∧
    circuit.overflow = false := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The rising edge: one pulse of two game ticks.** The lever is switched on before game
tick 1. The torch goes out in game tick 2, the two inner repeaters go off in game tick 4,
which releases the lock, and the output repeater is on after the game ticks 6 and 7 and off
from game tick 8 on. After game tick 12 the level is at rest with the lever on. -/
theorem rising :
    after observe schedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] =
        [started] ++ List.replicate 2 torchOut ++ List.replicate 2 spent ++
          List.replicate 2 pulse ++ List.replicate 5 spent ∧
      (rules.runSchedule (schedule.take 12) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 12) circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs long 1 12
  circuit_decide

assert_standard_axioms rising

/-- **The input may stay on for ever**: after its pulse the output repeater stays off for as long as
the lever is on. The torch and the three repeaters stay in their places, off. -/
theorem spent_for_ever (n : ℕ) :
    observe (rules.steps n (rules.runSchedule (schedule.take 12) circuit)) = spent ∧
      (rules.steps n (rules.runSchedule (schedule.take 12) circuit)).blocksAt
        [torch, delayer, lock, out] =
        [blk% "minecraft:redstone_wall_torch[facing=north,lit=false]",
          blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]",
          blk% "minecraft:repeater[delay=1,facing=south,locked=false,powered=false]",
          blk% "minecraft:repeater[delay=1,facing=west,locked=false,powered=false]"] ∧
      (rules.steps n (rules.runSchedule (schedule.take 12) circuit)).overflow = false := by
  rw [long_run_12, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, leverOn, torchLit, repeaterOn, repeaterLocked, Level.blockAt_advance,
    Level.blocksAt_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms spent_for_ever

/-- **The falling edge: no pulse.** The lever is switched off before game tick 13. The torch
is lit again in game tick 14, and in game tick 16 the two inner repeaters go on and the output
repeater is locked, off. The level is then at rest with the blocks it started with. -/
theorem falling :
    after observe schedule circuit [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] =
        [dark] ++ List.replicate 2 relit ++ List.replicate 9 armed ∧
      (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs long 13 24
  rw [long_run]
  circuit_decide

assert_standard_axioms falling

/-- **An input of six game ticks: the same pulse.** The lever is on after the game ticks 1 to
6. The output repeater is on after the game ticks 6 and 7; it is locked again in game tick 10,
off, and the level is at rest with the blocks it started with. -/
theorem six :
    after observe sixSchedule circuit
        [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] =
        [started] ++ List.replicate 2 torchOut ++ List.replicate 2 spent ++
          [pulse, some (false, false, false, false, false, true)] ++ List.replicate 2 relit ++
          List.replicate 9 armed ∧
      (rules.runSchedule sixSchedule circuit).world = circuit.world ∧
      (rules.runSchedule sixSchedule circuit).Quiescent ∧
      (rules.runSchedule sixSchedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs six 1 18
  rw [six_run]
  circuit_decide

assert_standard_axioms six

/-- **An input of four game ticks jams the limiter.** The lever is on after the game ticks 1
to 4. The output repeater switches on in game tick 6, but the torch is lit again in that game
tick, and in game tick 8 the locking repeater is back on: the output repeater is locked while
it is on. The level is then at rest, with the lever off and the output on. -/
theorem four_jams :
    after observe fourSchedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] =
        [started] ++ List.replicate 2 torchOut ++ [spent, dark] ++
          List.replicate 2 (some (false, true, false, false, false, true)) ++
          List.replicate 7 jammed ∧
      (rules.runSchedule fourSchedule circuit).Quiescent ∧
      (rules.runSchedule fourSchedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs four 1 14
  rw [four_run]
  circuit_decide

assert_standard_axioms four_jams

/-- **The jam is for ever**: after an input of four game ticks the output repeater stays on,
locked, with the lever off. -/
theorem jammed_for_ever (n : ℕ) :
    observe (rules.steps n (rules.runSchedule fourSchedule circuit)) = jammed ∧
      (rules.steps n (rules.runSchedule fourSchedule circuit)).overflow = false := by
  rw [four_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe, leverOn, torchLit, repeaterOn, repeaterLocked, Level.blockAt_advance,
    Level.overflow_advance]
  circuit_decide

assert_standard_axioms jammed_for_ever

/-- **An input of two game ticks: no pulse.** The lever is on after the game ticks 1 and 2.
The torch is out after the game ticks 2 and 3; the two inner repeaters are off after the game
ticks 4 and 5, with the lock released, and the output repeater stays off throughout. The level
is at rest with the blocks it started with. -/
theorem two :
    after observe twoSchedule circuit [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] =
        [started, torchOut, some (false, false, true, true, true, false)] ++
          List.replicate 2 relit ++ List.replicate 5 armed ∧
      (rules.runSchedule twoSchedule circuit).world = circuit.world ∧
      (rules.runSchedule twoSchedule circuit).Quiescent ∧
      (rules.runSchedule twoSchedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw_runs two 1 10
  rw [two_run]
  circuit_decide

assert_standard_axioms two

end Redstone.Theorems.Pulse.LockLimiter
