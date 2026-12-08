import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# The comparator fader clock

A loop of two comparators in which a signal goes round and fades, and a torch that charges the
loop again when the signal has faded out. The loop is the one of
`formal/RedstoneProps/RedstoneProps/FadeOutExtenderStretchesPulse.lean` (two comparators side by
side, pointing in opposite directions, joined at each end by dust), with a third piece of dust at
the west end that leads to a torch:

```
y = 1, seen from above, x to the right, on stone
z = 0:  t  x  a  >  b       t: the torch, on the north side of the block `S`
z = 1:  S  r  w  <  e       x, a, w: the dust of the west end      b, e: the dust of the east end
   x = -3 -2 -1  0  1       >: the comparator that reads `a` and emits into `b`
                            <: the comparator that reads `e` and emits into `w`
                            r: a repeater that reads `w` and points into the block `S`
```

While the loop carries a signal the repeater powers the block `S` and the torch is out. When
the signal has faded to nothing the repeater goes off, the torch lights and gives the dust `x`
15; two game ticks later the repeater is on again, and two game ticks after that the torch is
out: the loop has been charged for four game ticks, and the signal fades again, by two with
every lap of four game ticks. The output `b` shows 14, 12, 10, 8, 6, 4, 2 and then nothing.

**The repeater is needed.** With the torch on the block under the dust, so that the torch goes
out two game ticks after it has lit, the loop is charged for two game ticks only, and the
first comparator, which also takes two game ticks, finds its input gone when it looks: nothing
enters the loop, and the torch flickers until it burns out. The repeater keeps the torch lit
for two game ticks more. That variant was looked at with compiled code only and is not a
theorem here.

The layout is this file's own. The clock is started by placing the torch.

What is proved, about the real rules of the model:

* `circuit_quiescent`: the loop without its torch is at rest and dark.
* `one_period`: whether the torch is lit and the power of the output `b`, after each of the
  game ticks 37 to 72: the torch is lit in the last game tick of a period and the first three
  of the next, the output has 14 for four game ticks, then 12, 10, 8, 6, 4 and 2 for four game
  ticks each, and nothing for eight (the last seven game ticks of a period and the first of the
  next).
* `cycle`: the certificate. 36 game ticks take the level after game tick 37 to itself, moved
  on in time by 36 game ticks, with 90 more ticks scheduled: every block, block entity,
  scheduled tick and counter, and the torch's list of recent switches.

The certificate is one period. That the clock runs for ever is
`formal/RedstoneProps/RedstoneProps/ComparatorFaderClockRunsForever.lean`.
-/

set_option Elab.async false

namespace Redstone.Theorems.Clock.ComparatorFader

open Redstone.Theorems.Pulse

/-- The torch that charges the loop. -/
def torch : Pos := ⟨-3, 1, 0⟩

/-- The dust at the output of the first comparator: the output of the clock. -/
def out : Pos := ⟨1, 1, 0⟩

/-- The stone floor, 5 by 2. -/
def floor : List (Pos × Block) :=
  (List.range 5).flatMap fun x =>
    (List.range 2).map fun z => (⟨(x : ℤ) - 3, 0, z⟩, Block.plain .stone)

/-- The loop without the torch, everything off. -/
def circuit : Level :=
  .ofCells (floor ++ [
    (⟨-3, 1, 1⟩, .plain .stone),
    (⟨-2, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
    (⟨-1, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=side,west=side]"),
    (⟨0, 1, 0⟩, .comparator ⟨.west, .compare, false⟩),
    (out, blk% "minecraft:redstone_wire[east=none,north=none,power=0,south=side,west=side]"),
    (⟨-2, 1, 1⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]"),
    (⟨-1, 1, 1⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=none,west=side]"),
    (⟨0, 1, 1⟩, .comparator ⟨.east, .compare, false⟩),
    (⟨1, 1, 1⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=none,west=side]")])

/-- The torch is placed, lit, before game tick 1; 73 game ticks in all. -/
def schedule : Schedule :=
  [[.set torch (.redstoneWallTorch ⟨.north, true⟩)]] ++ Schedule.idle 72

/-- What is observed: is the torch lit, and the power of the output. -/
def observe (l : Level) : Option (Bool × ℕ) := do return (← torchLit l torch, ← l.dustPower out)

checkpoints state := schedule from circuit

/-- The loop without its torch is at rest and dark. -/
theorem circuit_quiescent : circuit.Quiescent ∧ circuit.dustPower out = some 0 := by circuit_decide

assert_standard_axioms circuit_quiescent

/-- **One period of 36 game ticks.** After each of the game ticks 37 to 72: the torch is lit
after game tick 37 and after the next two, the output has 14 after the game ticks 38 to 41,
then 12, 10, 8, 6, 4 and 2 for four game ticks each, nothing after the game ticks 66 to 72, and
after game tick 72 the torch is lit again. -/
theorem one_period :
    after observe schedule circuit (List.range' 37 36) =
        [some (true, 0), some (true, 14), some (true, 14), some (false, 14), some (false, 14)] ++
          [12, 10, 8, 6, 4, 2].flatMap (fun s => List.replicate 4 (some (false, s))) ++
          List.replicate 6 (some (false, 0)) ++ [some (true, 0)] ∧
      (rules.runSchedule (schedule.take 72) circuit).overflow = false := by
  rw [show List.range' 37 36 = [37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
    53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] from by
    decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 37 72
  circuit_decide

assert_standard_axioms one_period

/-- **The cycle certificate.** 36 game ticks take the level after game tick 37 to itself,
moved on in time by 36 game ticks, with 90 more ticks scheduled. -/
theorem cycle : rules.Cycle (rules.runSchedule (schedule.take 37) circuit) 36 90 := by
  rw [state_run_37]
  exact (Rules.steps_of_runs (k := 37) (m := 36) state_run_37 state_run_73
    (by circuit_decide)).trans (Level.eq_of_beqBlocks (by circuit_decide))

assert_standard_axioms cycle

end Redstone.Theorems.Clock.ComparatorFader
