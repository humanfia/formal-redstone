import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# The observer doorbell: an observer watching a door, and a note block

Side view (east is to the right, up is up):

```
y = 2:   d                d, D the two halves of an oak door
y = 1:   D  O> N          O observer, its face towards the lower half; N note block
y = 0:   S                S stone
```

The observer at `(1, 1, 0)` looks at the lower half of the door and has a note block behind
it. Opening or closing the door changes the state of both halves, so the observer gives a
pulse, and the note block, which plays on a rising edge, rings once: a doorbell without any
wiring in the door frame.

What is proved, about one run from the doorbell with the door closed (`schedule`): a player
opens the door (on its lower half) before game tick 1 and closes it (on its upper half) before
game tick 6, when the level has come to rest again.

* `bell_on_opening`: both halves are open after game tick 1. The observer is on after game
  ticks 2 and 3, and the note block is `powered` for exactly those two game ticks.
* `rests_after_opening`: after game tick 5 the blocks are those of the doorbell with the door
  open (`opened`), and the level is at rest.
* `bell_on_closing`: the same pulse for the closing, in the same run: both halves are closed
  after game tick 6, the observer is on and the note block powered after game ticks 7 and 8.
* `rings_once`: the note block plays exactly once per pulse. Playing is a block event that
  draws one `nextLong` from the level's random generator (`NoteBlock.triggerEvent`); the
  theorem says that the generator after the game tick in which the note block becomes powered
  (2 and 7) is the generator before it advanced by exactly one `nextLong`, that it does not
  move in the following game ticks, and that no block event is left queued.
* `rests_after_ringing`: after game tick 10 the blocks are those of the doorbell as built, the
  level is at rest, and nothing rings again, for ever.
* `muffled_bell`: the same circuit with a stone block on top of the note block, the door
  opened. The note block is powered and unpowered as before, but does not play: the generator
  does not move in the game tick in which it becomes powered. (`NoteBlock.playNote`: a block
  above silences a note block.)

The levels are loaded raw and are at rest (`levels_quiescent`). Both runs are followed with
`checkpoints`, which writes the level after every game tick as a literal; the door's property
`open`, a keyword of Lean, is quoted in those literals (`Redstone.Proof.quoteKeywordFields`).

Not stated: the sound itself. The model keeps the draw of the sound's seed and the game event
`note_block_play`, not the sound (`formal/Redstone/Redstone/Component/NoteBlock.lean`).
-/

set_option Elab.async false

namespace Redstone.Theorems.Observer.Doorbell

/-- The lower half of the door. -/
def lower : Pos := ⟨0, 1, 0⟩

/-- The upper half of the door. -/
def upper : Pos := ⟨0, 2, 0⟩

/-- The position of the observer. -/
def observer : Pos := ⟨1, 1, 0⟩

/-- The position of the note block. -/
def bell : Pos := ⟨2, 1, 0⟩

/-- The half `half` of the oak door, open or closed. -/
def door (half : DoubleBlockHalf) (isOpen : Bool) : Block :=
  .door .oak_door ⟨.north, half, .left, isOpen, false⟩

/-- The doorbell with the door open or closed: an oak door on a stone block, an observer
looking at its lower half, and a note block behind the observer. -/
def doorbell (isOpen : Bool) : Level :=
  .ofCells [(⟨0, 0, 0⟩, .plain .stone), (lower, door .lower isOpen), (upper, door .upper isOpen),
    (observer, .observer ⟨.west, false⟩), (bell, .note ⟨.harp, 0, false⟩)]

/-- The doorbell with the door closed. -/
def circuit : Level := doorbell false

/-- The doorbell with the door open. -/
def opened : Level := doorbell true

/-- The doorbell, door closed, with a stone block on top of the note block. -/
def muffled : Level :=
  .ofCells [(⟨0, 0, 0⟩, .plain .stone), (lower, door .lower false), (upper, door .upper false),
    (observer, .observer ⟨.west, false⟩), (bell, .note ⟨.harp, 0, false⟩),
    (⟨2, 2, 0⟩, .plain .stone)]

/-- A player uses the lower half of the door before game tick 1 and the upper half before
game tick 6; ten game ticks. -/
def schedule : Schedule := .first [.use lower .up] 5 ++ .first [.use upper .up] 5

/-- A player uses the lower half of the door before game tick 1; five game ticks. -/
def useLower : Schedule := .first [.use lower .up] 5

checkpoints state := schedule from circuit

checkpoints mstate := useLower from muffled

/-- The three levels as built are at rest. -/
theorem levels_quiescent : circuit.Quiescent ∧ opened.Quiescent ∧ muffled.Quiescent := by
  circuit_decide

assert_standard_axioms levels_quiescent

/-- The blocks of the door, the observer and the note block. -/
def reading (l : Level) : List Block := l.blocksAt [lower, upper, observer, bell]

/-- **Opening the door rings the bell.** After game tick 1 both halves of the door are open
and the observer and the note block are still off; after game ticks 2 and 3 the observer is on
and the note block powered; after game tick 4 both are off again. -/
theorem bell_on_opening :
    reading circuit =
        [door .lower false, door .upper false, .observer ⟨.west, false⟩,
          .note ⟨.harp, 0, false⟩] ∧
      reading (rules.runSchedule (schedule.take 1) circuit) =
        [door .lower true, door .upper true, .observer ⟨.west, false⟩,
          .note ⟨.harp, 0, false⟩] ∧
      reading (rules.runSchedule (schedule.take 2) circuit) =
        [door .lower true, door .upper true, .observer ⟨.west, true⟩, .note ⟨.harp, 0, true⟩] ∧
      reading (rules.runSchedule (schedule.take 3) circuit) =
        [door .lower true, door .upper true, .observer ⟨.west, true⟩, .note ⟨.harp, 0, true⟩] ∧
      reading (rules.runSchedule (schedule.take 4) circuit) =
        [door .lower true, door .upper true, .observer ⟨.west, false⟩,
          .note ⟨.harp, 0, false⟩] ∧
      (rules.runSchedule (schedule.take 4) circuit).overflow = false := by
  rw [state_run_1, state_run_2, state_run_3, state_run_4]
  circuit_decide

assert_standard_axioms bell_on_opening

/-- **After the opening the level rests with the door open.** After game tick 5 the blocks
are those of the doorbell with the door open, and the level is at rest. -/
theorem rests_after_opening :
    (rules.runSchedule (schedule.take 5) circuit).world = opened.world ∧
      (rules.runSchedule (schedule.take 5) circuit).Quiescent ∧
      (rules.runSchedule (schedule.take 5) circuit).overflow = false := by
  rw [state_run_5]
  circuit_decide

assert_standard_axioms rests_after_opening

/-- **Closing the door rings the bell too.** In the same run, the player uses the upper half
before game tick 6: after game tick 6 both halves are closed; the observer is on and the note
block powered after game ticks 7 and 8, and both are off after game tick 9. -/
theorem bell_on_closing :
    reading (rules.runSchedule (schedule.take 6) circuit) =
        [door .lower false, door .upper false, .observer ⟨.west, false⟩,
          .note ⟨.harp, 0, false⟩] ∧
      reading (rules.runSchedule (schedule.take 7) circuit) =
        [door .lower false, door .upper false, .observer ⟨.west, true⟩,
          .note ⟨.harp, 0, true⟩] ∧
      reading (rules.runSchedule (schedule.take 8) circuit) =
        [door .lower false, door .upper false, .observer ⟨.west, true⟩,
          .note ⟨.harp, 0, true⟩] ∧
      reading (rules.runSchedule (schedule.take 9) circuit) =
        [door .lower false, door .upper false, .observer ⟨.west, false⟩,
          .note ⟨.harp, 0, false⟩] ∧
      (rules.runSchedule (schedule.take 9) circuit).overflow = false := by
  rw [state_run_6, state_run_7, state_run_8, state_run_9]
  circuit_decide

assert_standard_axioms bell_on_closing

/-- `RandomSource.nextLong()`, the value being dropped: the generator after two draws of 32
bits. This is what one playing of a note block does to the level's random generator. -/
def afterNextLong (r : JavaRandom) : JavaRandom := ((r.next 32).2.next 32).2

/-- **The bell rings exactly once each time.** In the game tick in which the note block
becomes powered (game tick 2 for the opening, 7 for the closing) the level's random generator
advances by exactly one `nextLong`, the draw of the one block event of the note block; in the
game ticks after it, up to game tick 5 and to the end of the run, the generator does not move.
No block event is left queued. (Game tick 6, in which the door is used, is left out: using a
door plays its sound, which is not part of the bell.) -/
theorem rings_once :
    (rules.runSchedule (schedule.take 2) circuit).random =
        afterNextLong (rules.runSchedule (schedule.take 1) circuit).random ∧
      (rules.runSchedule (schedule.take 5) circuit).random =
        (rules.runSchedule (schedule.take 2) circuit).random ∧
      (rules.runSchedule (schedule.take 2) circuit).blockEvents = [] ∧
      (rules.runSchedule (schedule.take 7) circuit).random =
        afterNextLong (rules.runSchedule (schedule.take 6) circuit).random ∧
      (rules.runSchedule schedule circuit).random =
        (rules.runSchedule (schedule.take 7) circuit).random ∧
      (rules.runSchedule (schedule.take 7) circuit).blockEvents = [] ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run_1, state_run_2, state_run_5, state_run_6, state_run_7, state_run]
  circuit_decide

assert_standard_axioms rings_once

/-- **Nothing rings until the door is used again.** After game tick 10 the blocks are those of
the doorbell as built, with the door closed, and the level is at rest: the door stays closed,
the observer off and the note block unpowered, for ever. -/
theorem rests_after_ringing (n : ℕ) :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      reading (rules.steps n (rules.runSchedule schedule circuit)) =
        [door .lower false, door .upper false, .observer ⟨.west, false⟩,
          .note ⟨.harp, 0, false⟩] ∧
      (rules.steps n (rules.runSchedule schedule circuit)).overflow = false := by
  have hreading : ∀ l : Level, reading (l.advance n) = reading l := fun _ => rfl
  rw [state_run, rules.steps_of_quiescent (by circuit_decide), hreading, Level.overflow_advance]
  circuit_decide

assert_standard_axioms rests_after_ringing

/-- **A block on top silences the bell.** With a stone block above the note block the pulse is
the same, the note block is powered after game ticks 2 and 3 and unpowered after game tick 4,
but it does not play: the random generator is after game tick 4 what it was after game
tick 1. -/
theorem muffled_bell :
    reading (rules.runSchedule (useLower.take 1) muffled) =
        [door .lower true, door .upper true, .observer ⟨.west, false⟩,
          .note ⟨.harp, 0, false⟩] ∧
      reading (rules.runSchedule (useLower.take 2) muffled) =
        [door .lower true, door .upper true, .observer ⟨.west, true⟩, .note ⟨.harp, 0, true⟩] ∧
      reading (rules.runSchedule (useLower.take 3) muffled) =
        [door .lower true, door .upper true, .observer ⟨.west, true⟩, .note ⟨.harp, 0, true⟩] ∧
      reading (rules.runSchedule (useLower.take 4) muffled) =
        [door .lower true, door .upper true, .observer ⟨.west, false⟩,
          .note ⟨.harp, 0, false⟩] ∧
      (rules.runSchedule (useLower.take 2) muffled).random =
        (rules.runSchedule (useLower.take 1) muffled).random ∧
      (rules.runSchedule (useLower.take 4) muffled).random =
        (rules.runSchedule (useLower.take 1) muffled).random ∧
      (rules.runSchedule (useLower.take 4) muffled).overflow = false := by
  rw [mstate_run_1, mstate_run_2, mstate_run_3, mstate_run_4]
  circuit_decide

assert_standard_axioms muffled_bell

end Redstone.Theorems.Observer.Doorbell
