import RedstoneProps.DropperPushesIntoContainer.Basic
import RedstoneProps.ButtonGivesFixedLengthPulse.Trace
import RedstoneProps.RestingHoppersStayForever

/-!
# A hopper delay line: seven game ticks per hopper

A long delay built from items instead of repeaters: a dropper sends one item into a line of
hoppers, the item takes seven game ticks to cross each hopper, and a comparator at the end
reads the chest it falls into. No item elevator and no clock: the item goes once along a flat
line. The layout is this file's own; the parts are the usual hopper line (`Hopper/Chain.lean`
proves the seven game ticks per hopper and why the order of the hoppers does not matter) with a
dropper at the input and a comparator at the output.

```
y = 1, seen from above (x to the east, z to the south), on stone where needed:

x =      0    1    2    3    4    5    6    7    8
z = -1:  L                                              L lever on a stone block (input)
z =  0:  D>   H>   H>   H>   H>   H>   K    C>   M      D> dropper facing east, one item
                                                        H> hopper pointing east   K chest
                                                        C> comparator reading K   M lamp
```

The lever stands beside the dropper and powers it without powering it strongly, so the hopper
next to the dropper is not locked.

What is proved, the lever being switched on before game tick 1 (`delay`):

* the dropper fires after game tick 4; the item is in the five hoppers after game ticks 4, 11,
  18, 25 and 32, **seven game ticks per hopper**, and in the chest after game tick 39;
* the comparator gives 1 and the lamp lights after game tick 41, and not before: **a delay of
  41 game ticks** (20.5 redstone ticks) from five hoppers, where a repeater gives at most 8 game
  ticks;
* the item is never in two places and never lost: there is exactly one item in the line after
  every game tick;
* after game tick 50 every hopper is empty and the level is at rest with its hoppers having
  nothing to do (`Level.QuiescentBE`), so the lamp stays lit for ever (`lit_for_ever`).

With `n` hoppers the delay is `4 + 7 n + 2` game ticks; that is checked here for `n = 5` only.
The line is one-shot: the item stays in the chest, and the line is ready again only when an
item is put back into the dropper, which no input of this run does.

The level is loaded raw. A hopper is a ticking block entity, so the level is not quiescent
before the item has arrived; the statements before game tick 50 are about a bounded run.
-/

set_option Elab.async false

-- The theorem is a conjunction of many equations between tuples, and the instance that
-- decides such an equation is large.
set_option synthInstance.maxSize 100000

namespace Redstone.Theorems.Misc.HopperDelayLine

open Redstone.Theorems.Dropper Redstone.Theorems.Pulse

/-- The lever: the input. -/
def lever : Pos := ⟨0, 1, -1⟩

/-- The dropper. -/
def dropper : Pos := ⟨0, 1, 0⟩

/-- The chest at the end of the line. -/
def chest : Pos := ⟨6, 1, 0⟩

/-- The comparator that reads the chest. -/
def comparator : Pos := ⟨7, 1, 0⟩

/-- The lamp: the output. -/
def lamp : Pos := ⟨8, 1, 0⟩

/-- The containers of the line, from the dropper to the chest. -/
def line : List Pos := (List.range 7).map fun x => ⟨x, 1, 0⟩

/-- The delay line: one piece of redstone in the dropper, the lever off. -/
def circuit : Level :=
  .ofCells ([(⟨0, 0, -1⟩, .plain .stone), (⟨0, 0, 0⟩, .plain .stone), (⟨7, 0, 0⟩, .plain .stone),
      (lever, .lever ⟨.floor, .north, false⟩), (dropper, .dropper ⟨.east, false⟩)] ++
      ((List.range 5).map fun k => ((⟨k + 1, 1, 0⟩ : Pos), Block.hopper ⟨true, .east⟩)) ++
      [(chest, .chest ⟨.north, .single, false⟩),
        (comparator, .comparator ⟨.west, .compare, false⟩), (lamp, .redstoneLamp ⟨false⟩)])
    [(dropper, .dropper { items := (Inventory.empty 9).setItem 0 (.of "minecraft:redstone" 1) })]

/-- The lever on before game tick 1; 50 game ticks. -/
def schedule : Schedule := .first [.use lever .up] 50

/-- The output the comparator has stored; `none` if there is no comparator. -/
def output (l : Level) : Option ℕ :=
  match l.blockEntities comparator with
  | some (.comparator d) => some d.output
  | _ => none

/-- The number of items in each container of the line, from the dropper to the chest; `none`
unless every container is there. -/
def counts (l : Level) : Option (List ℕ) := line.mapM fun p => itemTotal l [p]

/-- The line with the item in its `i`-th container (0: the dropper, 6: the chest). -/
def at_ (i : ℕ) : List ℕ := (List.range 7).map fun j => if j = i then 1 else 0

/-- What is observed: where the item is, the comparator's output, and the lamp. -/
def observe (l : Level) : Option (List ℕ × ℕ × Block) := do
  return (← counts l, ← output l, l.blockAt lamp)

/-- A dark lamp. -/
abbrev dark : Block := .redstoneLamp ⟨false⟩

/-- A lit lamp. -/
abbrev lit : Block := .redstoneLamp ⟨true⟩

checkpoints state := schedule from circuit

/-- At the start the item is in the dropper and the lamp is dark. -/
theorem start : observe circuit = some (at_ 0, 0, dark) := by
  circuit_decide

assert_standard_axioms start

/-- **The delay.** Where the item is, the comparator's output and the lamp after each of the 50
game ticks: in the dropper until game tick 3, in the five hoppers from game ticks 4, 11, 18, 25
and 32, in the chest from game tick 39; the lamp lit from game tick 41. At the end the level is
at rest with nothing for its hoppers to do. -/
theorem delay :
    after observe schedule circuit (List.range' 1 50) =
        List.replicate 3 (some (at_ 0, 0, dark)) ++ List.replicate 7 (some (at_ 1, 0, dark)) ++
          List.replicate 7 (some (at_ 2, 0, dark)) ++ List.replicate 7 (some (at_ 3, 0, dark)) ++
          List.replicate 7 (some (at_ 4, 0, dark)) ++ List.replicate 7 (some (at_ 5, 0, dark)) ++
          List.replicate 2 (some (at_ 6, 0, dark)) ++ List.replicate 10 (some (at_ 6, 1, lit)) ∧
      (rules.runSchedule schedule circuit).QuiescentBE ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 1 50 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48, 49, 50] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 50
  rw [state_run]
  circuit_decide

assert_standard_axioms delay

/-- **The lamp stays lit for ever** after game tick 50. -/
theorem lit_for_ever (n : ℕ) :
    (rules.steps n (rules.runSchedule schedule circuit)).blockAt lamp = lit ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  have h : (rules.runSchedule schedule circuit).QuiescentBE := by
    rw [state_run]
    circuit_decide
  rw [Rules.blockAt_steps_of_quiescentBE h, Rules.overflow_steps_of_quiescentBE h, state_run]
  circuit_decide

assert_standard_axioms lit_for_ever

end Redstone.Theorems.Misc.HopperDelayLine
