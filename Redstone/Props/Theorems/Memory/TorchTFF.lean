import Redstone.Props.Theorems.Memory.Observe
-- Heavy chain:
import Redstone.Props.Theorems.PistonDoor.Compact3x3

/-!
# A T flip-flop of torches and dust only

The torch-only T flip-flop "design A" of the Minecraft Wiki (page *Redstone circuits/Memory*,
section "T flip-flops"; 10 torches and, as built here, 29 pieces of dust, where the wiki's table
says 28; no repeater): a community design, built here as the wiki's diagram shows it. Each
rising edge of the input `T` toggles the output `Q`; the falling edge does nothing, and `T` may
stay on for any time.

The diagram, one layer on a stone floor, seen from above (x to the right, z down):

```
        x = 0   1   2   3   4   5   6   7   8   9   10  11
  z = 0         #   w   r   r   #   r   r   e   #r
  z = 1         r               n       r       #t
  z = 2     Q   r   e   #   r   r       r       r
  z = 3         r       r               r       s
  z = 4         #   w   r   #r  w       r       #r
  z = 5         r               r       r   #r  #t  r   T
  z = 6         r   r   r   e   #   r   r
```

`#`: stone; `r`: dust; `w`, `e`, `n`, `s`: a torch on the side of the stone to its west, east,
north or south; `#r`: stone with dust on top; `#t`: stone with a torch on top. `T` is a lever on
the floor (the input), and `Q` marks the end of the dust that carries the output: `Q` is the
power of the dust at `(1, 1, 2)`. Everything stands on a floor of stone at `y = 0`; the
components are at `y = 1`, and what is on top of a stone at `y = 2`.

What is proved, about the real rules of the model (`Q` is 15 when the output is on):

* `circuit_quiescent`: the level as built, with the lever off and `Q = 15`, is at rest.
* **Every rising edge toggles, nothing else does** (`toggles`): the lever is switched on and
  off twice, 20 game ticks each; `Q` is 0, 0, 15, 15 at the ends of the four halves, and the
  level is at rest at each of them, so it holds for ever there (`holds_while_on`).
* **Cost.** Each edge switches four or five blocks, but they are dust and torches next to dust,
  which the kernel evaluates slowly (`Redstone/Props/Proof/README.md`: about 0.16 s for each change
  of a dust's power, and a line that switches off changes each of its dust several times):
  the two cycles take two minutes and a peak of 5.7 GB, so this file is on the heavy
  chain.
* **Timing** (`edge_timing`): `Q` goes off in game tick `k + 5` and on in game tick `k + 7`
  when the lever is used before game tick `k`.
* **A short pulse toggles once** (`short_pulse`): the lever on for two game ticks only.
* `back_to_start`: after the two cycles the blocks are those the circuit started with.

The level is loaded raw with the lever off. Placed block by block it settles to this state,
except for the dust at `(5, 1, 5)`, south of the torch at `(5, 1, 4)`, which is a dot until
the circuit first runs and a north-south line from then on; the level here has the line, the
state the circuit returns to.

Two pieces of dust that carry no power, at `(3, 1, 4)` and on the stone at `(4, 2, 4)`, are in
the shapes that placing the blocks one by one gives them: a block update from outside joins them
up the step, on the real server as in the model, and nothing else changes (the scenario
`settle-poke`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.TorchTFF

/-- The input lever `T`. -/
def lever : Pos := ⟨11, 1, 5⟩

/-- The dust of the output `Q`. -/
def output : Pos := ⟨1, 1, 2⟩

/-- The stone floor, `x` from 0 to 11 and `z` from 0 to 6. -/
def floor : List (Pos × Block) :=
  (List.range 12).flatMap fun x =>
    (List.range 7).map fun z => (⟨(x : ℤ), 0, (z : ℤ)⟩, Block.plain .stone)

/-- The stone blocks on the floor (`#` in the diagram). -/
def stones : List Pos := [
  ⟨1, 1, 0⟩, ⟨5, 1, 0⟩, ⟨9, 1, 0⟩, ⟨9, 1, 1⟩, ⟨3, 1, 2⟩, ⟨1, 1, 4⟩, ⟨4, 1, 4⟩, ⟨9, 1, 4⟩,
  ⟨8, 1, 5⟩, ⟨9, 1, 5⟩, ⟨5, 1, 6⟩]

/-- The dust, the torches and the levers, as the circuit settles. -/
def parts : List (Pos × Block) := [
  (⟨2, 1, 0⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=false]"),
  (⟨3, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨4, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨6, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=8,south=none,west=side]"),
  (⟨7, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=9,south=side,west=side]"),
  (⟨8, 1, 0⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=false]"),
  (⟨1, 1, 1⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=14,south=side,west=none]"),
  (⟨5, 1, 1⟩, blk% "minecraft:redstone_wall_torch[facing=south,lit=false]"),
  (⟨7, 1, 1⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=10,south=side,west=none]"),
  (⟨1, 1, 2⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=15,south=side,west=none]"),
  (⟨2, 1, 2⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=true]"),
  (⟨4, 1, 2⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨5, 1, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=none,west=side]"),
  (⟨7, 1, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=11,south=side,west=none]"),
  (⟨9, 1, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
  (⟨1, 1, 3⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=14,south=side,west=none]"),
  (⟨3, 1, 3⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
  (⟨7, 1, 3⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=12,south=side,west=none]"),
  (⟨9, 1, 3⟩, blk% "minecraft:redstone_wall_torch[facing=north,lit=false]"),
  (⟨2, 1, 4⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=false]"),
  (⟨3, 1, 4⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=none,west=side]"),
  (⟨5, 1, 4⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=true]"),
  (⟨7, 1, 4⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=13,south=side,west=none]"),
  (⟨1, 1, 5⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
  (⟨5, 1, 5⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=15,south=side,west=none]"),
  (⟨7, 1, 5⟩, blk% "minecraft:redstone_wire[east=up,north=side,power=14,south=side,west=none]"),
  (⟨10, 1, 5⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨11, 1, 5⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
  (⟨1, 1, 6⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=none,west=none]"),
  (⟨2, 1, 6⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨3, 1, 6⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨4, 1, 6⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=false]"),
  (⟨6, 1, 6⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=12,south=none,west=side]"),
  (⟨7, 1, 6⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=13,south=none,west=side]"),
  (⟨9, 2, 0⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=15,south=side,west=none]"),
  (⟨9, 2, 1⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨4, 2, 4⟩, blk% "minecraft:redstone_wire[east=none,north=none,power=0,south=none,west=none]"),
  (⟨9, 2, 4⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=15,south=side,west=none]"),
  (⟨8, 2, 5⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=none,west=side]"),
  (⟨9, 2, 5⟩, blk% "minecraft:redstone_torch[lit=true]")]

/-- The flip-flop with the lever off and `Q = 15`. -/
def circuit : Level := .ofCells (floor ++ stones.map (·, .plain .stone) ++ parts)

/-- The power of the dust of the output, `none` if there is no dust there. -/
def q (l : Level) : Option ℕ :=
  match l.blockAt output with
  | .redstoneWire s => some s.power.val
  | _ => none

/-- The lever and the output. -/
def state (l : Level) : Option Bool × Option ℕ := (leverAt? l lever, q l)

/-- Two cycles of the input: on for 20 game ticks, off for 20. -/
def schedule : Schedule :=
  .first [.use lever .up] 20 ++ .first [.use lever .up] 20 ++
    .first [.use lever .up] 20 ++ .first [.use lever .up] 20

/-- A pulse of two game ticks, then 20 game ticks. -/
def pulse : Schedule := .first [.use lever .up] 2 ++ .first [.use lever .up] 20

checkpoints state := schedule from circuit
checkpoints pulseRun := pulse from circuit

/-- The circuit as built is at rest, the lever off and `Q = 15`. -/
theorem circuit_quiescent : circuit.Quiescent ∧ state circuit = (some false, some 15) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Each rising edge toggles `Q`, the falling edge does not.** The lever and `Q` at the end of
each of the four halves of the schedule, each a level at rest. -/
theorem toggles :
    ([20, 40, 60, 80].map fun k => state (rules.runSchedule (schedule.take k) circuit)) =
      [(some true, some 0), (some false, some 0), (some true, some 15), (some false, some 15)] ∧
      (rules.runSchedule (schedule.take 20) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 40) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 60) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 80) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 80) circuit).overflow = false := by
  simp only [List.map_cons, List.map_nil]
  rw [state_run_20, state_run_40, state_run_60, state_run_80]
  circuit_decide

assert_standard_axioms toggles

/-- **While the input stays on, `Q` holds for ever**, after either edge. -/
theorem holds_while_on (n : ℕ) :
    state (rules.steps n (rules.runSchedule (schedule.take 20) circuit)) = (some true, some 0) ∧
      state (rules.steps n (rules.runSchedule (schedule.take 60) circuit)) =
        (some true, some 15) := by
  rw [state_run_20, state_run_60, rules.steps_of_quiescent (l := state_20) (by circuit_decide),
    rules.steps_of_quiescent (l := state_60) (by circuit_decide)]
  simp only [state, q, leverAt?, Level.blockAt_advance]
  circuit_decide

assert_standard_axioms holds_while_on

/-- **Timing.** The lever is used before game tick 1: `Q` is 15 after game tick 5 and 0 after
game tick 6. It is used again before game ticks 21 and 41: `Q` is 0 after game tick 47 and 15
after game tick 48. -/
theorem edge_timing :
    q (rules.runSchedule (schedule.take 5) circuit) = some 15 ∧
      q (rules.runSchedule (schedule.take 6) circuit) = some 0 ∧
      q (rules.runSchedule (schedule.take 47) circuit) = some 0 ∧
      q (rules.runSchedule (schedule.take 48) circuit) = some 15 := by
  rw [state_run_5, state_run_6, state_run_47, state_run_48]
  circuit_decide

assert_standard_axioms edge_timing

/-- **A pulse of two game ticks toggles once**: the lever is used before game ticks 1 and 3;
20 game ticks later `Q` is 0 and the level is at rest. -/
theorem short_pulse :
    state (rules.runSchedule pulse circuit) = (some false, some 0) ∧
      (rules.runSchedule pulse circuit).Quiescent ∧
      (rules.runSchedule pulse circuit).overflow = false := by
  rw [pulseRun_run]
  circuit_decide

assert_standard_axioms short_pulse

/-- After the two cycles the blocks and block entities are those the circuit started with, and
the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).blockEntities = circuit.blockEntities ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

end Redstone.Theorems.Memory.TorchTFF
