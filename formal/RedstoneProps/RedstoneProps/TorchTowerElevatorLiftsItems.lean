import RedstoneProps.DropperPushesIntoContainer.Basic

/-!
# A dropper item elevator with a torch tower

```
y = 5    C            C  chest
y = 4    D S          D  droppers facing up
y = 3    D i          S  stone
y = 2    D S          i  redstone torch standing on the stone below it
y = 1    D i          b  stone button on the east face of the lowest stone
y = 0      S b
         x = 0 1 2
```

The community's dropper elevator: a column of four droppers that face up, a chest on top, and
beside the column a torch tower, stone and torch in turn. The button is the input; the tower
carries its signal up the column, two game ticks (one redstone tick) per torch, and inverts it
at every torch. The lowest dropper holds two pieces of redstone.

How the droppers are powered. A lit torch powers the dropper beside it and, strongly, the stone
above it, which powers the dropper beside that stone. So the lower torch drives the droppers 1
and 2 and the upper torch the droppers 3 and 4. Dropper 2 is also powered through the position
above it (quasi-connectivity) when the upper torch is lit. At rest the lower torch is lit, the
upper one is not, and the droppers 1 and 2 are `triggered`.

One press of the button is one pulse of 20 game ticks. The button is pressed before the game
ticks 1, 31, 61 and 91, and 120 game ticks are played. With `t` the game tick of a press:

* the lower torch goes out in game tick `t + 1` and the upper torch lights in `t + 3`; the
  droppers 2, 3 and 4 are triggered then, and tick in `t + 7`, in the order 2, 4, 3;
* the button comes out in game tick `t + 19`, the lower torch lights in `t + 21` and the upper
  one goes out in `t + 23`; dropper 1 is triggered in `t + 21` and ticks in `t + 25`. Dropper 2
  gets no rising edge here: it is powered all the time, first through the position above it
  and then by the stone beside it;
* after game tick `t + 25` the level is at rest again.

So every dropper ticks once per pulse, and the theorems state **where the items are after each
pulse**. In the tick order 2, 4, 3 an item in dropper 2 rises two levels in one game tick
(dropper 2 passes it to dropper 3, which ticks later), an item in dropper 4 enters the chest,
and an item in dropper 1 rises one level at the end of the pulse. An item needs three pulses
from the lowest dropper to the chest: one level, two levels, and the step into the chest. The
two items follow each other one pulse apart, and both are in the chest in game tick 98, the
eighth game tick of the fourth pulse. It is not true of this layout that a pulse lifts an
item by exactly one level; the statement here is what the game does.

No item is lost: the four droppers and the chest hold two items together at every game tick.
At the end the level is at rest, with both items in the chest, for ever.

Each dropper has at most one filled slot, so the slot it picks does not depend on the level's
random number generator.

The level is loaded raw, in the state in which the model leaves the blocks when they are placed
one by one and left alone; the first theorem shows that it is at rest.
-/

set_option Elab.async false

namespace Redstone.Theorems.Dropper.TorchTowerElevator

/-- The position of the lowest dropper, where the items start. -/
def dropper1 : Pos := ⟨0, 1, 0⟩

/-- The position of the second dropper. -/
def dropper2 : Pos := ⟨0, 2, 0⟩

/-- The position of the third dropper. -/
def dropper3 : Pos := ⟨0, 3, 0⟩

/-- The position of the highest dropper. -/
def dropper4 : Pos := ⟨0, 4, 0⟩

/-- The position of the chest. -/
def chest : Pos := ⟨0, 5, 0⟩

/-- The position of the button. -/
def button : Pos := ⟨2, 0, 0⟩

/-- The position of the lower torch, beside dropper 1. -/
def torch1 : Pos := ⟨1, 1, 0⟩

/-- The position of the upper torch, beside dropper 3. -/
def torch3 : Pos := ⟨1, 3, 0⟩

/-- Four droppers facing up, a chest on top, the torch tower beside them and the button on its
lowest stone. The lowest dropper holds two pieces of redstone. The lower torch is lit and the
droppers 1 and 2 are triggered. -/
def circuit : Level :=
  .ofCells [(⟨1, 0, 0⟩, .plain .stone), (button, .button .stone_button ⟨.wall, .east, false⟩),
    (torch1, .redstoneTorch ⟨true⟩), (⟨1, 2, 0⟩, .plain .stone),
    (torch3, .redstoneTorch ⟨false⟩), (⟨1, 4, 0⟩, .plain .stone),
    (dropper1, .dropper ⟨.up, true⟩), (dropper2, .dropper ⟨.up, true⟩),
    (dropper3, .dropper ⟨.up, false⟩), (dropper4, .dropper ⟨.up, false⟩),
    (chest, .chest ⟨.north, .single, false⟩)]
    [(dropper1, .dropper { items := (Inventory.empty 9).setItem 0 (.of "minecraft:redstone" 2) })]

/-- The button is pressed before the game ticks 1, 31, 61 and 91; 120 game ticks in all. -/
def schedule : Schedule :=
  .first [.use button .east] 30 ++ Schedule.first [.use button .east] 30 ++
    Schedule.first [.use button .east] 30 ++ Schedule.first [.use button .east] 30

checkpoints state := schedule from circuit

/-- What the four droppers, from the lowest, and the chest hold. -/
def column (l : Level) : Option (List (List (ℕ × String × ℕ))) :=
  [dropper1, dropper2, dropper3, dropper4, chest].mapM (contents l)

/-- The button, the two torches and the four droppers. -/
def parts : List Pos := [button, torch1, torch3, dropper1, dropper2, dropper3, dropper4]

/-- The states of the button, the torches and the droppers: whether the button is pressed, the
torches are lit and the droppers are triggered. -/
def partStates (pressed lit1 lit3 t1 t2 t3 t4 : Bool) : List Block :=
  [.button .stone_button ⟨.wall, .east, pressed⟩, .redstoneTorch ⟨lit1⟩, .redstoneTorch ⟨lit3⟩,
    .dropper ⟨.up, t1⟩, .dropper ⟨.up, t2⟩, .dropper ⟨.up, t3⟩, .dropper ⟨.up, t4⟩]

/-- The states at rest: button out, lower torch lit, droppers 1 and 2 triggered. -/
def atRest : List Block := partStates false true false true true false false

/-- The circuit as built is at rest, with both items in the lowest dropper. -/
theorem start :
    circuit.Quiescent ∧ circuit.blocksAt parts = atRest ∧
      column circuit = some [[(0, "minecraft:redstone", 2)], [], [], [], []] := by
  circuit_decide

assert_standard_axioms start

/-- **The pulse climbs the tower.** The press is in game tick 1. The lower torch is still lit
after game tick 1 and out after game tick 2, and with it the droppers 1 and 2 are no longer
triggered. The upper torch is still dark after game tick 3 and lit after game tick 4, which
triggers the droppers 2, 3 and 4: their ticks are due four game ticks later, in the order 2,
4, 3. -/
theorem rising_edge :
    (rules.runSchedule (schedule.take 1) circuit).blocksAt parts =
        partStates true true false true true false false ∧
      (rules.runSchedule (schedule.take 2) circuit).blocksAt parts =
        partStates true false false false false false false ∧
      (rules.runSchedule (schedule.take 3) circuit).blocksAt parts =
        partStates true false false false false false false ∧
      (rules.runSchedule (schedule.take 4) circuit).blocksAt parts =
        partStates true false true false true true true ∧
      (rules.runSchedule (schedule.take 4) circuit).pending =
        [(dropper2, .dropper, 4, .normal), (dropper4, .dropper, 4, .normal),
          (dropper3, .dropper, 4, .normal), (button, .stone_button, 16, .normal)] ∧
      (rules.runSchedule (schedule.take 4) circuit).overflow = false := by
  rw [state_run_1, state_run_2, state_run_3, state_run_4]
  circuit_decide

assert_standard_axioms rising_edge

/-- **The end of the pulse.** The button is pressed after game tick 19 and out after game tick
20. The lower torch lights in game tick 22 and triggers dropper 1, whose tick is due four game
ticks later; dropper 2 stays triggered throughout. The upper torch goes out in game tick 24,
and the droppers 3 and 4 are no longer triggered. -/
theorem falling_edge :
    (rules.runSchedule (schedule.take 19) circuit).blocksAt parts =
        partStates true false true false true true true ∧
      (rules.runSchedule (schedule.take 20) circuit).blocksAt parts =
        partStates false false true false true true true ∧
      (rules.runSchedule (schedule.take 21) circuit).blocksAt parts =
        partStates false false true false true true true ∧
      (rules.runSchedule (schedule.take 22) circuit).blocksAt parts =
        partStates false true true true true true true ∧
      (rules.runSchedule (schedule.take 22) circuit).pending =
        [(torch3, .redstone_torch, 2, .normal), (dropper1, .dropper, 4, .normal)] ∧
      (rules.runSchedule (schedule.take 23) circuit).blocksAt parts =
        partStates false true true true true true true ∧
      (rules.runSchedule (schedule.take 24) circuit).blocksAt parts = atRest ∧
      (rules.runSchedule (schedule.take 24) circuit).overflow = false := by
  rw [state_run_19, state_run_20, state_run_21, state_run_22, state_run_23, state_run_24]
  circuit_decide

assert_standard_axioms falling_edge

/-- **The first pulse.** The droppers 2, 3 and 4 tick in game tick 8 and are empty, so nothing
moves. Dropper 1 ticks in game tick 26, and not before: one item rises to dropper 2. The level
is then at rest, in the states of the start. -/
theorem first_pulse :
    column (rules.runSchedule (schedule.take 8) circuit) =
        some [[(0, "minecraft:redstone", 2)], [], [], [], []] ∧
      column (rules.runSchedule (schedule.take 25) circuit) =
        some [[(0, "minecraft:redstone", 2)], [], [], [], []] ∧
      column (rules.runSchedule (schedule.take 26) circuit) =
        some [[(0, "minecraft:redstone", 1)], [(0, "minecraft:redstone", 1)], [], [], []] ∧
      (rules.runSchedule (schedule.take 26) circuit).blocksAt parts = atRest ∧
      (rules.runSchedule (schedule.take 26) circuit).pending = [] ∧
      (rules.runSchedule (schedule.take 26) circuit).overflow = false := by
  rw [state_run_8, state_run_25, state_run_26]
  circuit_decide

assert_standard_axioms first_pulse

/-- **The second pulse** (press in game tick 31). In game tick 38 the item of dropper 2 rises
two levels at once, into dropper 4: dropper 2 passes it to dropper 3, whose tick runs later in
the same game tick, after that of dropper 4. In game tick 56 the second item rises from
dropper 1 to dropper 2. -/
theorem second_pulse :
    column (rules.runSchedule (schedule.take 37) circuit) =
        some [[(0, "minecraft:redstone", 1)], [(0, "minecraft:redstone", 1)], [], [], []] ∧
      column (rules.runSchedule (schedule.take 38) circuit) =
        some [[(0, "minecraft:redstone", 1)], [], [], [(0, "minecraft:redstone", 1)], []] ∧
      column (rules.runSchedule (schedule.take 55) circuit) =
        some [[(0, "minecraft:redstone", 1)], [], [], [(0, "minecraft:redstone", 1)], []] ∧
      column (rules.runSchedule (schedule.take 56) circuit) =
        some [[], [(0, "minecraft:redstone", 1)], [], [(0, "minecraft:redstone", 1)], []] ∧
      (rules.runSchedule (schedule.take 56) circuit).blocksAt parts = atRest ∧
      (rules.runSchedule (schedule.take 56) circuit).overflow = false := by
  rw [state_run_37, state_run_38, state_run_55, state_run_56]
  circuit_decide

assert_standard_axioms second_pulse

/-- **The third pulse** (press in game tick 61). In game tick 68 the first item goes from
dropper 4 into the chest, and the second one from dropper 2 to dropper 4. Dropper 1 is empty,
so nothing moves at the end of the pulse. -/
theorem third_pulse :
    column (rules.runSchedule (schedule.take 67) circuit) =
        some [[], [(0, "minecraft:redstone", 1)], [], [(0, "minecraft:redstone", 1)], []] ∧
      column (rules.runSchedule (schedule.take 68) circuit) =
        some [[], [], [], [(0, "minecraft:redstone", 1)], [(0, "minecraft:redstone", 1)]] ∧
      column (rules.runSchedule (schedule.take 90) circuit) =
        some [[], [], [], [(0, "minecraft:redstone", 1)], [(0, "minecraft:redstone", 1)]] ∧
      (rules.runSchedule (schedule.take 90) circuit).blocksAt parts = atRest ∧
      (rules.runSchedule (schedule.take 90) circuit).overflow = false := by
  rw [state_run_67, state_run_68, state_run_90]
  circuit_decide

assert_standard_axioms third_pulse

/-- **The fourth pulse** (press in game tick 91). In game tick 98 the second item goes from
dropper 4 into the chest, onto the first one. -/
theorem fourth_pulse :
    column (rules.runSchedule (schedule.take 97) circuit) =
        some [[], [], [], [(0, "minecraft:redstone", 1)], [(0, "minecraft:redstone", 1)]] ∧
      column (rules.runSchedule (schedule.take 98) circuit) =
        some [[], [], [], [], [(0, "minecraft:redstone", 2)]] ∧
      (rules.runSchedule (schedule.take 98) circuit).overflow = false := by
  rw [state_run_97, state_run_98]
  circuit_decide

assert_standard_axioms fourth_pulse

/-- The items in the four droppers and the chest, together, after `k` game ticks. -/
def total (k : ℕ) : Option ℕ :=
  itemTotal (rules.runSchedule (schedule.take k) circuit)
    [dropper1, dropper2, dropper3, dropper4, chest]

/-- **No item is lost or made**: at the start and after every one of the 120 game ticks the
droppers and the chest hold two items together. -/
theorem conservation (k : ℕ) (hk : k ≤ 120) : total k = some 2 := by
  unfold total
  interval_cases k
  · rw [List.take_zero, Rules.runSchedule_nil]
    circuit_decide
  all_goals first
    | (rw [state_run_1]; circuit_decide)
    | (rw [state_run_2]; circuit_decide)
    | (rw [state_run_3]; circuit_decide)
    | (rw [state_run_4]; circuit_decide)
    | (rw [state_run_5]; circuit_decide)
    | (rw [state_run_6]; circuit_decide)
    | (rw [state_run_7]; circuit_decide)
    | (rw [state_run_8]; circuit_decide)
    | (rw [state_run_9]; circuit_decide)
    | (rw [state_run_10]; circuit_decide)
    | (rw [state_run_11]; circuit_decide)
    | (rw [state_run_12]; circuit_decide)
    | (rw [state_run_13]; circuit_decide)
    | (rw [state_run_14]; circuit_decide)
    | (rw [state_run_15]; circuit_decide)
    | (rw [state_run_16]; circuit_decide)
    | (rw [state_run_17]; circuit_decide)
    | (rw [state_run_18]; circuit_decide)
    | (rw [state_run_19]; circuit_decide)
    | (rw [state_run_20]; circuit_decide)
    | (rw [state_run_21]; circuit_decide)
    | (rw [state_run_22]; circuit_decide)
    | (rw [state_run_23]; circuit_decide)
    | (rw [state_run_24]; circuit_decide)
    | (rw [state_run_25]; circuit_decide)
    | (rw [state_run_26]; circuit_decide)
    | (rw [state_run_27]; circuit_decide)
    | (rw [state_run_28]; circuit_decide)
    | (rw [state_run_29]; circuit_decide)
    | (rw [state_run_30]; circuit_decide)
    | (rw [state_run_31]; circuit_decide)
    | (rw [state_run_32]; circuit_decide)
    | (rw [state_run_33]; circuit_decide)
    | (rw [state_run_34]; circuit_decide)
    | (rw [state_run_35]; circuit_decide)
    | (rw [state_run_36]; circuit_decide)
    | (rw [state_run_37]; circuit_decide)
    | (rw [state_run_38]; circuit_decide)
    | (rw [state_run_39]; circuit_decide)
    | (rw [state_run_40]; circuit_decide)
    | (rw [state_run_41]; circuit_decide)
    | (rw [state_run_42]; circuit_decide)
    | (rw [state_run_43]; circuit_decide)
    | (rw [state_run_44]; circuit_decide)
    | (rw [state_run_45]; circuit_decide)
    | (rw [state_run_46]; circuit_decide)
    | (rw [state_run_47]; circuit_decide)
    | (rw [state_run_48]; circuit_decide)
    | (rw [state_run_49]; circuit_decide)
    | (rw [state_run_50]; circuit_decide)
    | (rw [state_run_51]; circuit_decide)
    | (rw [state_run_52]; circuit_decide)
    | (rw [state_run_53]; circuit_decide)
    | (rw [state_run_54]; circuit_decide)
    | (rw [state_run_55]; circuit_decide)
    | (rw [state_run_56]; circuit_decide)
    | (rw [state_run_57]; circuit_decide)
    | (rw [state_run_58]; circuit_decide)
    | (rw [state_run_59]; circuit_decide)
    | (rw [state_run_60]; circuit_decide)
    | (rw [state_run_61]; circuit_decide)
    | (rw [state_run_62]; circuit_decide)
    | (rw [state_run_63]; circuit_decide)
    | (rw [state_run_64]; circuit_decide)
    | (rw [state_run_65]; circuit_decide)
    | (rw [state_run_66]; circuit_decide)
    | (rw [state_run_67]; circuit_decide)
    | (rw [state_run_68]; circuit_decide)
    | (rw [state_run_69]; circuit_decide)
    | (rw [state_run_70]; circuit_decide)
    | (rw [state_run_71]; circuit_decide)
    | (rw [state_run_72]; circuit_decide)
    | (rw [state_run_73]; circuit_decide)
    | (rw [state_run_74]; circuit_decide)
    | (rw [state_run_75]; circuit_decide)
    | (rw [state_run_76]; circuit_decide)
    | (rw [state_run_77]; circuit_decide)
    | (rw [state_run_78]; circuit_decide)
    | (rw [state_run_79]; circuit_decide)
    | (rw [state_run_80]; circuit_decide)
    | (rw [state_run_81]; circuit_decide)
    | (rw [state_run_82]; circuit_decide)
    | (rw [state_run_83]; circuit_decide)
    | (rw [state_run_84]; circuit_decide)
    | (rw [state_run_85]; circuit_decide)
    | (rw [state_run_86]; circuit_decide)
    | (rw [state_run_87]; circuit_decide)
    | (rw [state_run_88]; circuit_decide)
    | (rw [state_run_89]; circuit_decide)
    | (rw [state_run_90]; circuit_decide)
    | (rw [state_run_91]; circuit_decide)
    | (rw [state_run_92]; circuit_decide)
    | (rw [state_run_93]; circuit_decide)
    | (rw [state_run_94]; circuit_decide)
    | (rw [state_run_95]; circuit_decide)
    | (rw [state_run_96]; circuit_decide)
    | (rw [state_run_97]; circuit_decide)
    | (rw [state_run_98]; circuit_decide)
    | (rw [state_run_99]; circuit_decide)
    | (rw [state_run_100]; circuit_decide)
    | (rw [state_run_101]; circuit_decide)
    | (rw [state_run_102]; circuit_decide)
    | (rw [state_run_103]; circuit_decide)
    | (rw [state_run_104]; circuit_decide)
    | (rw [state_run_105]; circuit_decide)
    | (rw [state_run_106]; circuit_decide)
    | (rw [state_run_107]; circuit_decide)
    | (rw [state_run_108]; circuit_decide)
    | (rw [state_run_109]; circuit_decide)
    | (rw [state_run_110]; circuit_decide)
    | (rw [state_run_111]; circuit_decide)
    | (rw [state_run_112]; circuit_decide)
    | (rw [state_run_113]; circuit_decide)
    | (rw [state_run_114]; circuit_decide)
    | (rw [state_run_115]; circuit_decide)
    | (rw [state_run_116]; circuit_decide)
    | (rw [state_run_117]; circuit_decide)
    | (rw [state_run_118]; circuit_decide)
    | (rw [state_run_119]; circuit_decide)
    | (rw [state_run_120]; circuit_decide)

assert_standard_axioms conservation

/-- **At the end** the button, the torches and the droppers are as at the start, the droppers
are empty and both items are in one stack in the chest; the level is at rest and stays so for
ever. -/
theorem final (n : ℕ) :
    (rules.steps n (rules.runSchedule schedule circuit)).blocksAt parts = atRest ∧
      column (rules.steps n (rules.runSchedule schedule circuit)) =
        some [[], [], [], [], [(0, "minecraft:redstone", 2)]] ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  rw [state_run, rules.steps_of_quiescent (by circuit_decide)]
  simp only [Level.blocksAt_advance, Level.overflow_advance, column, contents_advance]
  circuit_decide

assert_standard_axioms final

end Redstone.Theorems.Dropper.TorchTowerElevator
