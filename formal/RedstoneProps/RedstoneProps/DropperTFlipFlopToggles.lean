import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# A T flip-flop of two droppers with a gated trigger

Two droppers that face each other and one item. Each pulse of the lever moves the item to the
other dropper; a comparator reads one of them and is the output, which so changes with every
pulse. Two droppers with a common trigger do not do this (`DropperPair`): both fire, and the
item ends where it was. Here the first dropper is triggered by every pulse, and the second one
only through a repeater that the comparator locks while the item is in the first dropper. So
with the item in the first dropper only the first one fires, and with the item in the second
one the first fires empty and the second fires two game ticks after it.

Seen from above, `x` to the right and `z` downwards; everything is at `y = 0` but the two
pieces of dust, which lie at `y = 1` on the two stone blocks at `x = -1`:

```
z = -2:   S+d   P    d        P: repeater (delay 1), reads the dust east of it, powers the
z = -1:   S+d   C    l           stone west of it;  d: dust;  S+d: stone with dust on top
z =  0:   D2    D1   S        C: comparator reading D1, its output goes north into the side
x:        -1    0    1           of P;  l: lever on the north side of the stone S
                              D1: first dropper, points west;  D2: second dropper, points east
```

The lever powers the stone it is on, and that stone triggers the first dropper, which it
touches; the second dropper does not touch it. The lever also powers the dust north of it,
which the repeater reads. The repeater powers the stone west of it; the dust on that stone
leads to the dust on the stone north of the second dropper, and that stone, powered by the
dust on it, triggers the second dropper. The comparator and the repeater stand on stone, as
does the dust north of the lever.

What is proved, for a pulse of four game ticks (the lever is switched on before game tick 1
and off before game tick 5; all times are game ticks, 1 redstone tick is 2 game ticks):

* `at_rest`: both states are quiescent. With the item in the first dropper the comparator
  gives 1 and the repeater is locked (and off); with the item in the second dropper the
  comparator gives 0 and the repeater is not locked.
* `pulse_with_item_in_first`: the first dropper fires in game tick 4 and the item is in the
  second dropper; the repeater is locked all the while and the second dropper is never
  triggered. The comparator gives 0 after game tick 6, and the repeater is unlocked then, when
  the lever is off already.
* `pulse_with_item_in_second`: the repeater is on after game ticks 2 to 5; the second dropper
  fires in game tick 6 and the item is in the first dropper. The comparator gives 1 after game
  tick 8 and locks the repeater, which is off by then.
* `toggles`: after the 16 game ticks of a pulse, every block of the circuit is the block of
  the other state, the item and the comparator output are those of the other state, and
  nothing is scheduled. The two states are taken to each other.
* `two_pulses`: two pulses, one after the other, bring the item back, from either state.
* `stays`: after a pulse the level is quiescent: the item stays in its new dropper and the
  comparator keeps its output for any number of further game ticks.

The levels are loaded raw. The shapes of the dust are those the model gives it when the blocks
are placed one by one; the locked repeater and the comparator output of the state with the
item in the first dropper are the ones the pulse from the other state ends in (`toggles`).

## Not proved

* **Pulses of other lengths.** The gate reads the comparator, which changes during a pulse:
  the input must be off before the comparator has seen the item leave the first dropper
  (game tick 6). With a pulse of ten game ticks the model moves the item to the second
  dropper and back again; this is not stated as a theorem. A button (20 game ticks) therefore
  needs a pulse shortener in front of this circuit.
* **For ever.** `toggles` equates the blocks, the item and the comparator output with those of
  the other state, not the whole level: the game time and the random number generator, which
  a dropper advances when it fires, differ. That any number of pulses alternates the state is
  an induction over an equality this file does not have.
-/

set_option Elab.async false

-- The theorems are conjunctions of many equations between tuples, and the instance that
-- decides such an equation is large.
set_option synthInstance.maxSize 100000

namespace Redstone.Theorems.ContainerSignal.DropperTFF

/-- The first dropper, which every pulse triggers. It points west, into the second one. -/
def first : Pos := ⟨0, 0, 0⟩

/-- The second dropper, which is triggered through the gate. It points east. -/
def second : Pos := ⟨-1, 0, 0⟩

/-- The lever, on the north side of the stone east of the first dropper. -/
def lever : Pos := ⟨1, 0, -1⟩

/-- The comparator that reads the first dropper: the output of the flip-flop. -/
def comparator : Pos := ⟨0, 0, -1⟩

/-- The gate: a repeater that the comparator locks. -/
def gate : Pos := ⟨0, 0, -2⟩

/-- The dust between the lever and the gate. -/
def dustIn : Pos := ⟨1, 0, -2⟩

/-- The dust on the stone the gate powers. -/
def dustOut : Pos := ⟨-1, 1, -2⟩

/-- The dust on the stone north of the second dropper. -/
def dustTrigger : Pos := ⟨-1, 1, -1⟩

/-- One piece of redstone in the first of nine slots. -/
def oneItem : Inventory := (Inventory.empty 9).setItem 0 (.of "minecraft:redstone" 1)

/-- The gate, a repeater of delay 1 that reads the dust east of it. -/
def gateBlock (locked powered : Bool) : Block :=
  .repeater ⟨⟨1, by decide, by decide⟩, .east, locked, powered⟩

/-- The blocks that are the same in both states: the droppers, the stone with the lever, the
stone under the comparator, the gate and the dust, the two stone blocks that carry dust, and
the three pieces of dust, all off. -/
def frame : List (Pos × Block) :=
  [(first, .dropper ⟨.west, false⟩), (second, .dropper ⟨.east, false⟩),
    (⟨1, 0, 0⟩, .plain .stone), (lever, .lever ⟨.wall, .north, false⟩),
    (⟨0, -1, -1⟩, .plain .stone), (⟨0, -1, -2⟩, .plain .stone), (⟨1, -1, -2⟩, .plain .stone),
    (⟨-1, 0, -2⟩, .plain .stone), (⟨-1, 0, -1⟩, .plain .stone),
    (dustIn, .redstoneWire ⟨.none, .none, 0, .side, .side⟩),
    (dustOut, .redstoneWire ⟨.none, .side, 0, .side, .none⟩),
    (dustTrigger, .redstoneWire ⟨.none, .side, 0, .side, .none⟩)]

/-- The item is in the first dropper: the comparator is on, with output 1, and the gate is
locked. -/
def itemInFirst : Level :=
  .ofCells (frame ++ [(comparator, .comparator ⟨.south, .compare, true⟩),
      (gate, gateBlock true false)])
    [(first, .dropper { items := oneItem }), (comparator, .comparator { output := 1 })]

/-- The item is in the second dropper: the comparator is off and the gate is not locked. -/
def itemInSecond : Level :=
  .ofCells (frame ++ [(comparator, .comparator ⟨.south, .compare, false⟩),
      (gate, gateBlock false false)])
    [(second, .dropper { items := oneItem })]

/-- One pulse of four game ticks: the lever is switched on before game tick 1 and off before
game tick 5; 16 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 4 ++ .first [.use lever .up] 12

/-- The number of items in the dropper at `p`; `none` if there is no dropper. -/
def dropperCount (l : Level) (p : Pos) : Option ℕ :=
  match l.blockEntities p with
  | some (.dropper d) => some (d.items.map (·.count)).sum
  | _ => none

/-- The output the comparator has stored; `none` if there is no comparator. -/
def output (l : Level) : Option ℕ :=
  match l.blockEntities comparator with
  | some (.comparator d) => some d.output
  | _ => none

/-- Whether the gate is on, and whether it is locked; `none` if the gate is not there. -/
def gateState (l : Level) : Option (Bool × Bool) :=
  match l.blockAt gate with
  | .repeater s => some (s.powered, s.locked)
  | _ => none

/-- What is observed: the numbers of items in the first and in the second dropper, the output
of the comparator, whether the gate is on, and whether the gate is locked. -/
def observe (l : Level) : Option (ℕ × ℕ × ℕ × Bool × Bool) := do
  let (on, locked) ← gateState l
  return (← dropperCount l first, ← dropperCount l second, ← output l, on, locked)

/-- The positions of all blocks of the circuit. -/
def positions : List Pos := frame.map (·.1) ++ [comparator, gate]

checkpoints first := schedule from itemInFirst
checkpoints second := schedule from itemInSecond
checkpoints again := schedule from first_16
checkpoints back := schedule from second_16

/-- Both states are at rest. With the item in the first dropper the comparator gives 1 and the
gate is locked; with the item in the second dropper the comparator gives 0 and the gate is
free. The gate is off in both. -/
theorem at_rest :
    itemInFirst.Quiescent ∧ itemInSecond.Quiescent ∧
      observe itemInFirst = some (1, 0, 1, false, true) ∧
      observe itemInSecond = some (0, 1, 0, false, false) := by
  circuit_decide

assert_standard_axioms at_rest

/-- **A pulse with the item in the first dropper moves it to the second.** Each line is the
state after one game tick: the items in the first dropper, the items in the second dropper,
the output of the comparator, whether the gate is on, whether the gate is locked. The first
dropper fires in game tick 4. The gate is locked and off until the comparator has dropped to 0
after game tick 6; the lever is off by then, so the gate stays off and the second dropper is
not triggered. -/
theorem pulse_with_item_in_first :
    observe (rules.runSchedule (schedule.take 1) itemInFirst) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 2) itemInFirst) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 3) itemInFirst) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 4) itemInFirst) =
        some (0, 1, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 5) itemInFirst) =
        some (0, 1, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 6) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 7) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 8) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 9) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 10) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 11) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 12) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 13) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 14) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 15) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 16) itemInFirst) =
        some (0, 1, 0, false, false) ∧
      (rules.runSchedule (schedule.take 16) itemInFirst).overflow = false := by
  rw [first_run_1, first_run_2, first_run_3, first_run_4, first_run_5, first_run_6,
    first_run_7, first_run_8, first_run_9, first_run_10, first_run_11, first_run_12,
    first_run_13, first_run_14, first_run_15, first_run_16]
  circuit_decide

assert_standard_axioms pulse_with_item_in_first

/-- **A pulse with the item in the second dropper moves it to the first.** The gate is free:
it is on after game ticks 2 to 5 and triggers the second dropper, which fires in game tick 6,
two game ticks after the first dropper has fired empty. The comparator gives 1 after game tick
8 and locks the gate, which is off again. -/
theorem pulse_with_item_in_second :
    observe (rules.runSchedule (schedule.take 1) itemInSecond) =
        some (0, 1, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 2) itemInSecond) =
        some (0, 1, 0, true, false) ∧
      observe (rules.runSchedule (schedule.take 3) itemInSecond) =
        some (0, 1, 0, true, false) ∧
      observe (rules.runSchedule (schedule.take 4) itemInSecond) =
        some (0, 1, 0, true, false) ∧
      observe (rules.runSchedule (schedule.take 5) itemInSecond) =
        some (0, 1, 0, true, false) ∧
      observe (rules.runSchedule (schedule.take 6) itemInSecond) =
        some (1, 0, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 7) itemInSecond) =
        some (1, 0, 0, false, false) ∧
      observe (rules.runSchedule (schedule.take 8) itemInSecond) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 9) itemInSecond) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 10) itemInSecond) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 11) itemInSecond) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 12) itemInSecond) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 13) itemInSecond) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 14) itemInSecond) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 15) itemInSecond) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.take 16) itemInSecond) =
        some (1, 0, 1, false, true) ∧
      (rules.runSchedule (schedule.take 16) itemInSecond).overflow = false := by
  rw [second_run_1, second_run_2, second_run_3, second_run_4, second_run_5, second_run_6,
    second_run_7, second_run_8, second_run_9, second_run_10, second_run_11, second_run_12,
    second_run_13, second_run_14, second_run_15, second_run_16]
  circuit_decide

assert_standard_axioms pulse_with_item_in_second

/-- **A pulse takes each state to the other.** After the 16 game ticks every block of the
circuit is the block of the other state, the observation is that of the other state, and
nothing is scheduled. -/
theorem toggles :
    (rules.runSchedule schedule itemInFirst).blocksAt positions =
        itemInSecond.blocksAt positions ∧
      observe (rules.runSchedule schedule itemInFirst) = observe itemInSecond ∧
      (rules.runSchedule schedule itemInFirst).pending = [] ∧
      (rules.runSchedule schedule itemInSecond).blocksAt positions =
        itemInFirst.blocksAt positions ∧
      observe (rules.runSchedule schedule itemInSecond) = observe itemInFirst ∧
      (rules.runSchedule schedule itemInSecond).pending = [] ∧
      (rules.runSchedule schedule itemInFirst).overflow = false ∧
      (rules.runSchedule schedule itemInSecond).overflow = false := by
  rw [first_run, second_run]
  circuit_decide

assert_standard_axioms toggles

/-- **Two pulses bring the item back**, from either state: after the first dropper has given
the item away, the second pulse finds the gate free; after the second dropper has given it
away, the second pulse finds the gate locked. -/
theorem two_pulses :
    observe (rules.runSchedule (schedule.andThen schedule) itemInFirst) =
        some (1, 0, 1, false, true) ∧
      observe (rules.runSchedule (schedule.andThen schedule) itemInSecond) =
        some (0, 1, 0, false, false) ∧
      (rules.runSchedule (schedule.andThen schedule) itemInFirst).overflow = false ∧
      (rules.runSchedule (schedule.andThen schedule) itemInSecond).overflow = false := by
  rw [Rules.runSchedule_andThen first_run again_run,
    Rules.runSchedule_andThen second_run back_run]
  circuit_decide

assert_standard_axioms two_pulses

/-- The observation does not depend on the clocks. -/
theorem observe_advance (l : Level) (n : ℕ) : observe (l.advance n) = observe l := rfl

assert_standard_axioms observe_advance

/-- **After a pulse the new state is kept for ever.** The level after the pulse is quiescent,
from either state: any number of further game ticks leaves the item where the pulse put it
and the comparator at its output, and the model reaches no bound. -/
theorem stays (n : ℕ) :
    observe (rules.steps n (rules.runSchedule schedule itemInFirst)) =
        some (0, 1, 0, false, false) ∧
      observe (rules.steps n (rules.runSchedule schedule itemInSecond)) =
        some (1, 0, 1, false, true) ∧
      (rules.steps n (rules.runSchedule schedule itemInFirst)).overflow = false ∧
      (rules.steps n (rules.runSchedule schedule itemInSecond)).overflow = false := by
  rw [first_run, second_run, rules.steps_of_quiescent (by circuit_decide),
    rules.steps_of_quiescent (by circuit_decide)]
  simp only [observe_advance, Level.overflow_advance]
  circuit_decide

assert_standard_axioms stays

end Redstone.Theorems.ContainerSignal.DropperTFF
