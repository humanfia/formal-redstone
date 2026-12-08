import RedstoneProps.QuiescentLevelStaysForever.Circuit
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# An airlock: two iron doors with a NOT gate between them

Two iron doors and one lever, wired so that one door is open when the other is closed: the
outer door has the signal of the lever, the inner door its negation (a redstone torch). This
is the interlock of an airlock, a mob-proof entrance or a one-way lock.

The bare interlock, seen from the south (x to the right, y up), all in the plane `z = 0`:

```
y = 2     A  L     B        L lever, on the block #
y = 1     A  #  T  B        T redstone torch on the east face of the block
y = 0     #  #  #  #        A the outer door, B the inner door; stone floor
x =      -1  0  1  2
```

and the same with a repeater (delay 1) between the block and the outer door:

```
y = 2  A     L     B
y = 1  A  R  #  T  B        R repeater, from the block to the door
y = 0  #  #  #  #  #
x =   -2 -1  0  1  2
```

The lever powers its block. The outer door `A` touches the block (or the repeater behind it);
the torch on the block is lit while the block is not powered, and the inner door `B` touches
the torch.

What is proved, with the lever switched on before game tick 1 and off again before game tick
6, as the list of (`A` open, `B` open) after each of the game ticks 1 to 10:

* `bare_overlap`: **the bare NOT gate is not an interlock.** The outer door opens in the game
  tick of the lever, and the torch goes out one game tick later: after game tick 1 *both doors
  are open*. After game tick 2 the inner door has closed. On the way back there is no such
  moment: the outer door closes at once, and the inner one opens one game tick later.
* `never_both_open`: **with the repeater the two doors are never open together.** The repeater
  delays the outer door by as much as the torch delays the inner one, in both directions, so
  the two doors change in the same game tick: after game tick 2 (`A` opens, `B` closes) and
  after game tick 7 (`A` closes, `B` opens). After every game tick of the run exactly one door
  is open and the other is closed.
* `rest_open`, `rest_closed`: the levels after game tick 5 and after game tick 10 are at rest,
  so each state lasts for ever; the level after game tick 10 has the blocks of the start.

"Never open together" is a statement about the levels between game ticks. Within the game
tick in which both doors change, one changes before the other; the model has no entity that
could walk through in that instant.

The arrangement of the blocks is this file's; the circuit (door, NOT gate, door) is the
community's. Both levels are loaded raw in the state with the lever off (`A` closed, torch
lit, `B` open) and are at rest (`circuit_quiescent`).

Checked against the server: the two levels are also recorded scenarios,
`conformance/data/scenarios/piston- door/airlock-bare.json` and
`conformance/data/scenarios/piston-door/airlock.json`, with the inputs of this file (repeated once),
so the conformance driver compares the model with the real server on them, game tick by game tick.
That tests the model; it is not part of the proof.
-/

set_option Elab.async false

namespace Redstone.Theorems.PistonDoor.Airlock

open Redstone.Theorems.Pulse

/-- The position of the lever, on the stone block at `(0, 1, 0)`. -/
def lever : Pos := ⟨0, 2, 0⟩

/-- The position of the torch. -/
def torch : Pos := ⟨1, 1, 0⟩

/-- The lower half of the inner door, next to the torch. -/
def inner : Pos := ⟨2, 1, 0⟩

/-- The lower half of the outer door in the bare interlock. -/
def outerBare : Pos := ⟨-1, 1, 0⟩

/-- The lower half of the outer door behind the repeater. -/
def outer : Pos := ⟨-2, 1, 0⟩

/-- An iron door (both halves) with its lower half at `(x, 1, 0)`, open and powered or
neither. -/
def door (x : ℤ) (on : Bool) : List (Pos × Block) :=
  [(⟨x, 1, 0⟩, .door .iron_door
      { facing := .north, half := .lower, hinge := .left, «open» := on, powered := on }),
    (⟨x, 2, 0⟩, .door .iron_door
      { facing := .north, half := .upper, hinge := .left, «open» := on, powered := on })]

/-- What both levels share: the floor, the block with the lever (off), the lit torch, and the
inner door, open. -/
def common : List (Pos × Block) :=
  [(⟨0, 0, 0⟩, .plain .stone), (⟨1, 0, 0⟩, .plain .stone), (⟨2, 0, 0⟩, .plain .stone),
    (⟨-1, 0, 0⟩, .plain .stone), (⟨0, 1, 0⟩, .plain .stone),
    (lever, .lever ⟨.floor, .north, false⟩),
    (torch, blk% "minecraft:redstone_wall_torch[facing=east,lit=true]")] ++ door 2 true

/-- The bare interlock: the outer door touches the block of the lever. -/
def bare : Level := .ofCells (common ++ door (-1) false)

/-- The interlock with a repeater between the block of the lever and the outer door. -/
def circuit : Level :=
  .ofCells (common ++ [(⟨-2, 0, 0⟩, .plain .stone),
    (⟨-1, 1, 0⟩, blk% "minecraft:repeater[delay=1,facing=east,locked=false,powered=false]")] ++
    door (-2) false)

/-- The lever is switched on before game tick 1 and off before game tick 6; ten game ticks. -/
def schedule : Schedule := .first [.use lever .up] 5 ++ .first [.use lever .up] 5

/-- Is the door whose lower half is at `p` open? Both halves have to say so. `none` unless
both halves are there, so that a door that is not open is never read off a missing one. -/
def isOpen (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p, l.blockAt ⟨p.x, p.y + 1, p.z⟩ with
  | .door _ a, .door _ b => some (a.«open» && b.«open»)
  | _, _ => none

/-- Is the door at `p` (both halves) closed? `none` unless both halves are there. -/
def isClosed (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p, l.blockAt ⟨p.x, p.y + 1, p.z⟩ with
  | .door _ a, .door _ b => some (!a.«open» && !b.«open»)
  | _, _ => none

checkpoints bareState := schedule from bare

checkpoints state := schedule from circuit

/-- Both levels are at rest as loaded, with the outer door closed and the inner door open. -/
theorem circuit_quiescent :
    bare.Quiescent ∧ circuit.Quiescent ∧
      (isClosed bare outerBare, isOpen bare inner) = (some true, some true) ∧
      (isClosed circuit outer, isOpen circuit inner) = (some true, some true) := by
  circuit_decide

assert_standard_axioms circuit_quiescent

/-- **The bare NOT gate lets both doors be open for one game tick.** (outer open, inner open)
after each of the game ticks 1 to 10: both after game tick 1; then the outer door alone; after
game tick 6 neither, and from game tick 7 the inner door alone. -/
theorem bare_overlap :
    after (fun l => (isOpen l outerBare, isOpen l inner)) schedule bare (List.range' 1 10) =
        [(some true, some true), (some true, some false), (some true, some false),
          (some true, some false), (some true, some false), (some false, some false),
          (some false, some true), (some false, some true), (some false, some true),
          (some false, some true)] ∧
      (rules.runSchedule schedule bare).overflow = false := by
  rw [show List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs bareState 1 10
  rw [bareState_run]
  circuit_decide

assert_standard_axioms bare_overlap

/-- **With the repeater, never both.** (outer open, inner open) and (outer closed, inner
closed) after each of the game ticks 1 to 10: the two doors change together, after game tick 2
and after game tick 7, and after every game tick one of them is open and the other is
closed. -/
theorem never_both_open :
    after (fun l => (isOpen l outer, isOpen l inner)) schedule circuit (List.range' 1 10) =
        [(some false, some true), (some true, some false), (some true, some false),
          (some true, some false), (some true, some false), (some true, some false),
          (some false, some true), (some false, some true), (some false, some true),
          (some false, some true)] ∧
      after (fun l => (isClosed l outer, isClosed l inner)) schedule circuit
          (List.range' 1 10) =
        [(some true, some false), (some false, some true), (some false, some true),
          (some false, some true), (some false, some true), (some false, some true),
          (some true, some false), (some true, some false), (some true, some false),
          (some true, some false)] ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 1 10 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 10
  rw [state_run]
  circuit_decide

assert_standard_axioms never_both_open

/-- With the lever on, the outer door stays open and the inner door closed for ever. -/
theorem rest_open (n : ℕ) :
    isOpen (rules.steps n (rules.runSchedule (schedule.take 5) circuit)) outer = some true ∧
      isClosed (rules.steps n (rules.runSchedule (schedule.take 5) circuit)) inner = some true ∧
      (rules.steps n (rules.runSchedule (schedule.take 5) circuit)).overflow = false := by
  rw [state_run_5, rules.steps_of_quiescent (by circuit_decide)]
  simp only [isOpen, isClosed, Level.blockAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms rest_open

/-- With the lever off again, the level has the blocks of the start, and the outer door stays
closed and the inner door open for ever. -/
theorem rest_closed (n : ℕ) :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      isClosed (rules.steps n (rules.runSchedule schedule circuit)) outer = some true ∧
      isOpen (rules.steps n (rules.runSchedule schedule circuit)) inner = some true ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [isOpen, isClosed, Level.blockAt_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms rest_closed

end Redstone.Theorems.PistonDoor.Airlock
