import Redstone.Props.Theorems.Memory.Observe
-- Heavy chain:
import Redstone.Props.Theorems.Memory.TorchTFF

/-!
# A JK flip-flop of torches and dust only

The torch-based JK flip-flop "design A" of the Minecraft Wiki (page *Redstone
circuits/Memory*, section "JK flip-flops and latches"): a community design, built here as the
wiki's diagram shows it. It is the torch-only T flip-flop of `TorchTFF.lean` with two more
torches: one, fed by `K`, can hold the gate that would set `Q`, the other, fed by `J`, the gate
that would reset it. On the rising edge of the clock `C`: `J = K = 0` holds, `J = 1, K = 0`
sets, `J = 0, K = 1` resets, `J = K = 1` toggles. There are no repeaters.

The diagram, one layer on a stone floor, seen from above (x to the right, z down):

```
        x = 0   1   2   3   4   5   6   7   8   9   10  11
  z = 0                         e   #   r   K
  z = 1                         r
  z = 2         #   w   r   r   #   r   r   e   #r
  z = 3         r               n       r       #t
  z = 4     Q   r   e   #   r   r       r       r
  z = 5         r       r               r       s
  z = 6         #   w   r   #r  w       r       #r
  z = 7         r               r       r   #r  #t  r   C
  z = 8         r   r   r   e   #   r   r
  z = 9                         r
  z = 10                        e   #   r   J
```

`#`: stone; `r`: dust; `w`, `e`, `n`, `s`: a torch on the side of the stone to its west, east,
north or south; `#r`: stone with dust on top; `#t`: stone with a torch on top. `J`, `K` and `C`
are levers on the floor, and `Q` marks the end of the dust that carries the output: `Q` is the
power of the dust at `(1, 1, 4)`. Everything stands on a floor of stone at `y = 0`; the
components are at `y = 1`, and what is on top of a stone at `y = 2`.

What is proved, about the real rules of the model (`Q` is 15 when the output is on):

* `circuit_quiescent`: the level as built, with the levers off and `Q = 15`, is at rest.
* **The full table**: eight clock pulses, one for each `(J, K, Q)`. Before each, `J` and `K`
  are set and the level comes to rest; the clock is switched on for 20 game ticks and off for
  20. At rest after the rising edge and again after the falling one, `Q` is as the table of
  the JK flip-flop says: hold, reset, set, toggle, from both values of `Q`; the falling edge
  changes nothing. The first four rows (hold and reset, `table`) are in this file, the last
  four (set and toggle, `table_set_toggle`) in `TorchJKFlipFlop/SetToggle.lean`, which goes on
  from the level this file ends in. Dust is what the kernel evaluates slowly
  (`Redstone/Props/Proof/README.md`: about 0.16 s for each change of a dust's power, and a line that
  switches off changes each of its dust several times); the eight rows together take about
  four and a half minutes, with a peak of 5 to 6 GB, so both files are on the heavy chain.
* **Rest** (`rests`, `rests_set_toggle`): every level of the table, before the rising edge,
  with the clock on and after the falling edge, is at rest, so `Q` holds there for ever.
* **Timing** (`edge_timing` and `set_timing`): when `Q` changes, it goes off in game tick
  `k + 5` and on in game tick `k + 7` after the clock lever is used before game tick `k`.
* `back_to_start` (in `SetToggle.lean`): after the table and the levers `J` and `K` off again,
  the blocks are those the circuit started with.

The level is loaded raw with the levers off. Placed block by block it settles to this state,
except for the dust at `(5, 1, 1)` and `(5, 1, 7)`, which are dots until the circuit first runs
and north-south lines from then on; the level here has the lines, the state the circuit returns
to.

Two pieces of dust that carry no power, at `(3, 1, 6)` and on the stone at `(4, 2, 6)`, are in
the shapes that placing the blocks one by one gives them: a block update from outside joins
them up the step, on the real server as in the model, and nothing else changes (the scenario
`settle-poke`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Memory.TorchJKFlipFlop

/-- The lever `J`. -/
def leverJ : Pos := ⟨8, 1, 10⟩

/-- The lever `K`. -/
def leverK : Pos := ⟨8, 1, 0⟩

/-- The clock lever `C`. -/
def leverC : Pos := ⟨11, 1, 7⟩

/-- The dust of the output `Q`. -/
def output : Pos := ⟨1, 1, 4⟩

/-- The stone floor, `x` from 0 to 11 and `z` from 0 to 10. -/
def floor : List (Pos × Block) :=
  (List.range 12).flatMap fun x =>
    (List.range 11).map fun z => (⟨(x : ℤ), 0, (z : ℤ)⟩, Block.plain .stone)

/-- The stone blocks on the floor (`#` in the diagram). -/
def stones : List Pos := [
  ⟨6, 1, 0⟩, ⟨1, 1, 2⟩, ⟨5, 1, 2⟩, ⟨9, 1, 2⟩, ⟨9, 1, 3⟩, ⟨3, 1, 4⟩, ⟨1, 1, 6⟩, ⟨4, 1, 6⟩,
  ⟨9, 1, 6⟩, ⟨8, 1, 7⟩, ⟨9, 1, 7⟩, ⟨5, 1, 8⟩, ⟨6, 1, 10⟩]

/-- The dust, the torches and the levers, as the circuit settles. -/
def parts : List (Pos × Block) := [
  (⟨5, 1, 0⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=true]"),
  (⟨7, 1, 0⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨8, 1, 0⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
  (⟨5, 1, 1⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=15,south=side,west=none]"),
  (⟨2, 1, 2⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=false]"),
  (⟨3, 1, 2⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨4, 1, 2⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨6, 1, 2⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=8,south=none,west=side]"),
  (⟨7, 1, 2⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=9,south=side,west=side]"),
  (⟨8, 1, 2⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=false]"),
  (⟨1, 1, 3⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=14,south=side,west=none]"),
  (⟨5, 1, 3⟩, blk% "minecraft:redstone_wall_torch[facing=south,lit=false]"),
  (⟨7, 1, 3⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=10,south=side,west=none]"),
  (⟨1, 1, 4⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=15,south=side,west=none]"),
  (⟨2, 1, 4⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=true]"),
  (⟨4, 1, 4⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨5, 1, 4⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=none,west=side]"),
  (⟨7, 1, 4⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=11,south=side,west=none]"),
  (⟨9, 1, 4⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
  (⟨1, 1, 5⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=14,south=side,west=none]"),
  (⟨3, 1, 5⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
  (⟨7, 1, 5⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=12,south=side,west=none]"),
  (⟨9, 1, 5⟩, blk% "minecraft:redstone_wall_torch[facing=north,lit=false]"),
  (⟨2, 1, 6⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=false]"),
  (⟨3, 1, 6⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=none,west=side]"),
  (⟨5, 1, 6⟩, blk% "minecraft:redstone_wall_torch[facing=east,lit=true]"),
  (⟨7, 1, 6⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=13,south=side,west=none]"),
  (⟨1, 1, 7⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=0,south=side,west=none]"),
  (⟨5, 1, 7⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=15,south=side,west=none]"),
  (⟨7, 1, 7⟩, blk% "minecraft:redstone_wire[east=up,north=side,power=14,south=side,west=none]"),
  (⟨10, 1, 7⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨11, 1, 7⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
  (⟨1, 1, 8⟩, blk% "minecraft:redstone_wire[east=side,north=side,power=0,south=none,west=none]"),
  (⟨2, 1, 8⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨3, 1, 8⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨4, 1, 8⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=false]"),
  (⟨6, 1, 8⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=12,south=none,west=side]"),
  (⟨7, 1, 8⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=13,south=none,west=side]"),
  (⟨5, 1, 9⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=15,south=side,west=none]"),
  (⟨5, 1, 10⟩, blk% "minecraft:redstone_wall_torch[facing=west,lit=true]"),
  (⟨7, 1, 10⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=0,south=none,west=side]"),
  (⟨8, 1, 10⟩, blk% "minecraft:lever[face=floor,facing=north,powered=false]"),
  (⟨9, 2, 2⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=15,south=side,west=none]"),
  (⟨9, 2, 3⟩, blk% "minecraft:redstone_torch[lit=true]"),
  (⟨4, 2, 6⟩, blk% "minecraft:redstone_wire[east=none,north=none,power=0,south=none,west=none]"),
  (⟨9, 2, 6⟩, blk% "minecraft:redstone_wire[east=none,north=side,power=15,south=side,west=none]"),
  (⟨8, 2, 7⟩, blk% "minecraft:redstone_wire[east=side,north=none,power=15,south=none,west=side]"),
  (⟨9, 2, 7⟩, blk% "minecraft:redstone_torch[lit=true]")]

/-- The flip-flop with the levers off and `Q = 15`. -/
def circuit : Level := .ofCells (floor ++ stones.map (·, .plain .stone) ++ parts)

/-- The power of the dust of the output, `none` if there is no dust there. -/
def q (l : Level) : Option ℕ :=
  match l.blockAt output with
  | .redstoneWire s => some s.power.val
  | _ => none

/-- `J`, `K`, the clock lever, and `Q`. -/
def state (l : Level) : Option Bool × Option Bool × Option Bool × Option ℕ :=
  (leverAt? l leverJ, leverAt? l leverK, leverAt? l leverC, q l)

/-- One clock pulse, 52 game ticks: the levers `ps` are used and 12 game ticks pass; the clock
is switched on for 20 game ticks and off for 20. -/
def pulse (ps : List Pos) : Schedule :=
  .first (ps.map fun p => .use p .up) 12 ++ .first [.use leverC .up] 20 ++
    .first [.use leverC .up] 20

/-- The first four pulses, with `(J, K)` = (0,0), (0,1), (0,1), (0,0) and `Q` before them 1,
1, 0, 0. The rising edges come before game ticks 13, 65, 117 and 169. -/
def schedule : Schedule :=
  pulse [] ++ pulse [leverK] ++ pulse [] ++ pulse [leverK]

checkpoints state := schedule from circuit

/-- The circuit as built is at rest, the levers off and `Q = 15`. -/
theorem circuit_quiescent :
    circuit.Quiescent ∧ state circuit = (some false, some false, some false, some 15) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **Hold and reset.** For each of the first four pulses: the state at rest before the rising
edge, 20 game ticks after it (the clock still on) and 20 game ticks after the falling edge.
The rows are hold 1, reset 1, reset 0, hold 0. -/
theorem table :
    ([12, 32, 52, 64, 84, 104, 116, 136, 156, 168, 188, 208].map fun k =>
        state (rules.runSchedule (schedule.take k) circuit)) =
      [(some false, some false, some false, some 15),
        (some false, some false, some true, some 15),
        (some false, some false, some false, some 15),
        (some false, some true, some false, some 15), (some false, some true, some true, some 0),
        (some false, some true, some false, some 0), (some false, some true, some false, some 0),
        (some false, some true, some true, some 0), (some false, some true, some false, some 0),
        (some false, some false, some false, some 0), (some false, some false, some true, some 0),
        (some false, some false, some false, some 0)] ∧
      (rules.runSchedule (schedule.take 208) circuit).overflow = false := by
  simp only [List.map_cons, List.map_nil]
  rw [state_run_12, state_run_32, state_run_52, state_run_64, state_run_84, state_run_104,
    state_run_116, state_run_136, state_run_156, state_run_168, state_run_188, state_run_208]
  circuit_decide

assert_standard_axioms table

/-- **The levels of the table are at rest**: before each rising edge, with the clock on 20 game
ticks after it, and after each falling edge; so `Q` holds for ever at each of them. -/
theorem rests :
    (rules.runSchedule (schedule.take 12) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 32) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 52) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 64) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 84) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 104) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 116) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 136) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 156) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 168) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 188) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 208) circuit).Quiescent := by
  rw [state_run_12, state_run_32, state_run_52, state_run_64, state_run_84, state_run_104,
    state_run_116, state_run_136, state_run_156, state_run_168, state_run_188, state_run_208]
  circuit_decide

assert_standard_axioms rests

/-- **Timing of a reset.** The clock lever is used before game tick 65 with `K = 1`: `Q` is 15
after game tick 69 and 0 after game tick 70. -/
theorem edge_timing :
    q (rules.runSchedule (schedule.take 69) circuit) = some 15 ∧
      q (rules.runSchedule (schedule.take 70) circuit) = some 0 := by
  rw [state_run_69, state_run_70]
  circuit_decide

assert_standard_axioms edge_timing


end Redstone.Theorems.Memory.TorchJKFlipFlop
