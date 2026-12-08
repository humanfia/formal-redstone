module

public import Redstone.Component.Comparator
public import RedstoneProps.QuiescentLevelStaysForever.Base

/-!
# Lemmas about the comparator

Generic facts about the comparator, over an arbitrary level; the theorems about concrete
circuits are in the analog entries of `formal/RedstoneProps`.

* **The formula.** `Comparator.output mode input side` is the closed form of what a comparator
  emits: in compare mode the input if the side input is not stronger and nothing otherwise, in
  subtract mode the input less the side input, never below zero. It is the same as the game's
  own case distinction (`output_eq_game`), for all natural numbers and so for all
  16 × 16 × 2 combinations of signals. `calculateOutputSignal_eq_output` says that
  `ComparatorBlock.calculateOutputSignal` computes `output` of the two signals the comparator
  reads, on any level, and reads only; `shouldTurnOn_eq` that the comparator wants to be on
  exactly when that output is not zero.
* **Reading only.** The input, the side input, the output and `shouldTurnOn` leave the level
  as it is (`inputSignal_eq`, `alternateSignal_eq`, ...); the values they return are named
  `input`, `side`, `controlInput`.
* **Two hypotheses**, both true of every level without entities and without saved data made
  by hand. The lemmas about the input ask that the level has no item frame the model could
  not read (`hasUnreadItemFrame l = false`, from `hasUnreadItemFrame_of_no_entities`):
  otherwise a comparator that looks behind a conductor sets `Level.overflow`. And a stored
  comparator output below zero at both sides adds to the output in subtract mode: the general
  form is `computed` (`calculateOutputSignal_eq`), which is `output` when the sides hold no
  such value (`sideBelow s p l = 0`, from `sideBelow_eq_zero`).
* **The side input rule** (`SignalGetter.getControlInputSignal`): a block of redstone counts
  15, redstone dust its power, a signal source its *direct* signal towards the comparator (a
  repeater or comparator that points at the side; a redstone torch at the side gives none,
  its direct signal goes up only), and every other block nothing, however strongly it is
  powered
  (`controlInput_redstone_block`, `controlInput_wire`, `controlInput_of_not_source`,
  `controlInput_of_source`). The side input is the stronger of the two sides (`side_eq`).
* **What it reads at the back** (`input_of_analog`, `input_through_conductor`,
  `input_of_frame`, `input_of_full`, `input_of_not_conductor`, `input_of_plain`): the measure
  of a block that can be measured; through one conductor that gives less than 15, the measure
  of the block behind it, or what an item frame in that block shows; otherwise the redstone
  signal, or the power of dust if that is more.
* **The delay is two game ticks.** `checkTickOnNeighbor_schedules`: a comparator whose stored
  output or whose `powered` property is out of date, with no tick of its own waiting,
  schedules exactly one tick two game ticks ahead and changes nothing else;
  `checkTickOnNeighbor_of_agrees`: one that is up to date does nothing.
* **Attribute lemmas**: the comparator gives its stored output to the block in front of it
  while it is powered, and nothing to any other side (`signal_comparator`).

## What is not proved here

* `refreshOutputState` (the scheduled tick) over an arbitrary level: it stores the new output
  in the block entity, and then, through `Level.setBlock` and `updateNeighborsInFront`, runs
  the reactions of every block around; what they do depends on the whole level. Its first
  half is `calculateOutputSignal_eq`; the whole tick is checked on concrete circuits
  (`formal/RedstoneProps/RedstoneProps/ComparatorComparesAndSubtracts.lean` and the files next to
  it).
* "The output follows the input two game ticks later" over an arbitrary level, for the same
  reason as for the repeater
  (`formal/RedstoneProps/RedstoneProps/RepeaterDelayIsTwiceSetting.lean`).
-/

@[expose] public section

namespace Redstone.Component.Comparator

/-! ### The formula -/

/-- What a comparator emits when it reads `input` at its back and `side` at its sides: in
compare mode the input, unless the side is stronger; in subtract mode the input less the side
(subtraction of natural numbers: never below zero). -/
def output (mode : ComparatorMode) (input side : ℕ) : ℕ :=
  match mode with
  | .compare => if side ≤ input then input else 0
  | .subtract => input - side

/-- Compare mode: the rear input if it is at least the side input, and nothing otherwise. -/
theorem output_compare (input side : ℕ) :
    output .compare input side = if side ≤ input then input else 0 := rfl

/-- Subtract mode: the rear input less the side input, never below zero. -/
theorem output_subtract (input side : ℕ) : output .subtract input side = input - side := rfl

/-- The closed form is the game's case distinction (`ComparatorBlock.calculateOutputSignal`):
nothing without an input, nothing if the side input is stronger, otherwise the input, less the
side input in subtract mode. -/
theorem output_eq_game (mode : ComparatorMode) (input side : ℕ) :
    output mode input side =
      if input = 0 then 0 else if side > input then 0
      else if mode = .subtract then input - side else input := by
  cases mode <;> simp only [output, reduceCtorEq, ↓reduceIte] <;> split_ifs <;> omega

/-- A comparator never emits more than it reads at its back. -/
theorem output_le (mode : ComparatorMode) (input side : ℕ) : output mode input side ≤ input := by
  cases mode <;> simp only [output] <;> (try split_ifs) <;> omega

/-- With nothing at its sides a comparator passes its input on unchanged, in both modes. -/
@[simp]
theorem output_side_zero (mode : ComparatorMode) (input : ℕ) : output mode input 0 = input := by
  cases mode <;> simp [output]

/-- Without an input a comparator emits nothing. -/
@[simp]
theorem output_input_zero (mode : ComparatorMode) (side : ℕ) : output mode 0 side = 0 := by
  cases mode <;> simp [output]

/-- A side input stronger than the input switches the comparator off, in both modes. -/
theorem output_of_lt (mode : ComparatorMode) {input side : ℕ} (h : input < side) :
    output mode input side = 0 := by
  cases mode <;> simp only [output] <;> (try split_ifs) <;> omega

/-- Equal inputs: compare mode passes the input, subtract mode gives nothing. This is the one
case in which the two modes differ in whether the comparator is on. -/
theorem output_self (mode : ComparatorMode) (input : ℕ) :
    output mode input input = if mode = .compare then input else 0 := by
  cases mode <;> simp [output]

/-- The comparator emits something exactly when there is an input and the side input is
weaker, or equal in compare mode: the condition of `ComparatorBlock.shouldTurnOn`. -/
theorem output_ne_zero_iff (mode : ComparatorMode) (input side : ℕ) :
    output mode input side ≠ 0 ↔
      input ≠ 0 ∧ (side < input ∨ (input = side ∧ mode = .compare)) := by
  cases mode <;> simp only [output, reduceCtorEq, and_true, and_false, or_false] <;>
    (try split_ifs) <;> omega

/-- The analog inverter: a subtract comparator with a full signal at its back turns a side
input `s` into `15 - s`, and doing it twice gives `s` back. -/
theorem output_subtract_invert {s : ℕ} (h : s ≤ 15) :
    output .subtract 15 (output .subtract 15 s) = s := by
  simp only [output]
  omega

/-- Signals stay signals: an input of at most 15 gives an output of at most 15. -/
theorem output_le_fifteen (mode : ComparatorMode) {input : ℕ} (side : ℕ) (h : input ≤ 15) :
    output mode input side ≤ 15 :=
  (output_le mode input side).trans h

/-- What `ComparatorBlock.calculateOutputSignal` returns when the side input is `side` and,
if both sides are comparators with a stored output below zero, `below` under zero: the game's
case distinction, in which subtracting a negative side input adds to the input. -/
def computed (mode : ComparatorMode) (input side below : ℕ) : ℕ :=
  if input = 0 then 0 else if side > input then 0
  else if mode = .subtract then input - side + below else input

/-- With no side input below zero, `computed` is `output`. -/
@[simp]
theorem computed_zero (mode : ComparatorMode) (input side : ℕ) :
    computed mode input side 0 = output mode input side := by
  rw [output_eq_game]
  rfl

/-- In compare mode a side input below zero changes nothing. -/
theorem computed_compare (input side below : ℕ) :
    computed .compare input side below = output .compare input side := by
  rw [output_eq_game]
  simp [computed]

/-! ### What the comparator reads, as functions of the level -/

/-- The value of `DiodeBlock.getInputSignal` for the comparator `s` at `p` in the level `l`: the
redstone signal the block behind gives, or the power of the redstone dust there if that is
more. -/
def diodeInput (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level) : ℕ :=
  if l.signalAt env (p.step (facing s)) (facing s) ≥ 15 then
    l.signalAt env (p.step (facing s)) (facing s)
  else max (l.signalAt env (p.step (facing s)) (facing s))
    (wirePower (l.blockAt (p.step (facing s))))

/-- The value of `ComparatorBlock.getInputSignal`: what the comparator `s` at `p` reads at its
back in the level `l`. The measure of the block behind if it has one; behind a conductor that
gives less than 15, the measure of the block after it if that has one, or what an item frame
in that block shows, whichever is more; otherwise `diodeInput`. -/
def input (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level) : ℕ :=
  if (l.blockAt (p.step (facing s))).attrs.analog then
    (env.block (l.blockAt (p.step (facing s)))).analogSignal l (p.step (facing s))
      (facing s).opposite
  else if diodeInput s p env l < 15 && (l.blockAt (p.step (facing s))).isConductor then
    match getItemFrame l (facing s) ((p.step (facing s)).step (facing s)) with
    | none =>
      if (l.blockAt ((p.step (facing s)).step (facing s))).attrs.analog then
        (env.block (l.blockAt ((p.step (facing s)).step (facing s)))).analogSignal l
          ((p.step (facing s)).step (facing s)) (facing s).opposite
      else diodeInput s p env l
    | some frame =>
      if (l.blockAt ((p.step (facing s)).step (facing s))).attrs.analog then
        max frame.analogOutput
          ((env.block (l.blockAt ((p.step (facing s)).step (facing s)))).analogSignal l
            ((p.step (facing s)).step (facing s)) (facing s).opposite)
      else frame.analogOutput
  else diodeInput s p env l

/-- The value of `SignalGetter.getControlInputSignal(q, d, false)`: what the block at `q` gives
to the side of a diode. `d` points from the diode to `q`. -/
def controlInput (q : Pos) (d : Direction) (env : Env) (l : Level) : ℕ :=
  if (l.blockAt q).is .redstone_block then 15
  else if (l.blockAt q).is .redstone_wire then wirePower (l.blockAt q)
  else if (l.blockAt q).attrs.signalSource then l.directSignalAt env q d
  else 0

/-- The value of `DiodeBlock.getAlternateSignal`: the side input of the comparator `s` at `p`
in the level `l`. -/
def side (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level) : ℕ :=
  max (controlInput (p.step (clockWise (facing s))) (clockWise (facing s)) env l)
    (controlInput (p.step (counterClockWise (facing s))) (counterClockWise (facing s)) env l)

/-- How far below zero the signal is that the block at `q` gives to the side of a diode
(`controlInputBelow`): the amount by which the stored output of a powered comparator that
points at the diode is below zero. `d` points from the diode to `q`. -/
def controlBelow (q : Pos) (d : Direction) (l : Level) : ℕ :=
  match l.blockAt q with
  | .comparator side => if facing side = d && side.powered then outputBelow l q else 0
  | _ => 0

/-- How far the side input of the comparator `s` at `p` is below zero (`alternateBelow`): the
larger of the two sides is below zero only if both are. -/
def sideBelow (s : Blocks.Comparator) (p : Pos) (l : Level) : ℕ :=
  min (controlBelow (p.step (clockWise (facing s))) (clockWise (facing s)) l)
    (controlBelow (p.step (counterClockWise (facing s))) (counterClockWise (facing s)) l)

/-- A side gives a signal below zero only if a comparator there stores one. -/
theorem controlBelow_le (q : Pos) (d : Direction) (l : Level) :
    controlBelow q d l ≤ outputBelow l q := by
  unfold controlBelow
  split
  · split
    · exact le_rfl
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- In a level in which no comparator stores an output below zero, which is every level the
game itself made, no side input is below zero. -/
theorem sideBelow_eq_zero (s : Blocks.Comparator) (p : Pos) (l : Level)
    (h : ∀ q, outputBelow l q = 0) : sideBelow s p l = 0 := by
  have h₁ := controlBelow_le (p.step (clockWise (facing s))) (clockWise (facing s)) l
  rw [h] at h₁
  exact Nat.eq_zero_of_le_zero ((Nat.min_le_left _ _).trans h₁)

/-- A level without entities has no item frame the model could not read. -/
theorem hasUnreadItemFrame_of_no_entities (l : Level) (h : l.entities = []) :
    hasUnreadItemFrame l = false := by
  simp [hasUnreadItemFrame, h]

/-- A level without entities has no item frame for a comparator to read. -/
theorem getItemFrame_of_no_entities (l : Level) (d : Direction) (q : Pos)
    (h : l.entities = []) : getItemFrame l d q = none := by
  simp [getItemFrame, h]

/-! ### Reading leaves the level as it is -/

/-- Unfolds the monad of a computation that only reads, with the given lemmas about the
computations it calls, and splits its case distinctions. -/
local syntax "read_only" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| read_only [$ls,*]) =>
    `(tactic| repeat (first
      | rfl
      | simp only [bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure, get, getThe,
          MonadStateOf.get, liftM, monadLift, MonadLift.monadLift, StateT.get, read, readThe,
          MonadReaderOf.read, ReaderT.read, Level.getSignal, Level.getDirectSignal,
          Level.getBlock, Level.behaviour, $ls,*]
      | split
      | contradiction))

/-- `DiodeBlock.getInputSignal` only reads the level, and returns `diodeInput`. -/
theorem diodeInputSignal_eq (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level) :
    diodeInputSignal s p env l = (diodeInput s p env l, l) := by
  unfold diodeInput diodeInputSignal
  read_only []

/-- `SignalGetter.getControlInputSignal` only reads the level, and returns `controlInput`. -/
theorem controlInputSignal_eq (q : Pos) (d : Direction) (env : Env) (l : Level) :
    controlInputSignal q d env l = (controlInput q d env l, l) := by
  unfold controlInput controlInputSignal
  read_only []

/-- `DiodeBlock.getAlternateSignal` only reads the level, and returns `side`. -/
theorem alternateSignal_eq (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level) :
    alternateSignal s p env l = (side s p env l, l) := by
  unfold side alternateSignal
  read_only [controlInputSignal_eq]

/-- `controlInputBelow` only reads the level, and returns `controlBelow`. -/
theorem controlInputBelow_eq (q : Pos) (d : Direction) (env : Env) (l : Level) :
    controlInputBelow q d env l = (controlBelow q d l, l) := by
  unfold controlBelow controlInputBelow
  read_only []

/-- `alternateBelow` only reads the level, and returns `sideBelow`. -/
theorem alternateBelow_eq (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level) :
    alternateBelow s p env l = (sideBelow s p l, l) := by
  unfold sideBelow alternateBelow
  read_only [controlInputBelow_eq]

/-- `ComparatorBlock.getInputSignal` only reads the level, and returns `input`, in a level
without an item frame that the model could not read. -/
theorem inputSignal_eq (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (hframes : hasUnreadItemFrame l = false) :
    inputSignal s p env l = (input s p env l, l) := by
  unfold input inputSignal
  cases hf : getItemFrame l (facing s) ((p.step (facing s)).step (facing s)) <;>
    read_only [diodeInputSignal_eq, hframes, hf, Bool.false_eq_true, ↓reduceIte]

/-! ### The side input rule -/

/-- A block of redstone at the side counts as 15. -/
theorem controlInput_redstone_block (q : Pos) (d : Direction) (env : Env) (l : Level)
    (h : (l.blockAt q).is .redstone_block = true) : controlInput q d env l = 15 := by
  simp [controlInput, h]

/-- Redstone dust at the side counts with its power, whatever its shape: it need not point at
the comparator. -/
theorem controlInput_wire (q : Pos) (d : Direction) (env : Env) (l : Level)
    (w : Blocks.RedstoneWire) (h : l.blockAt q = .redstoneWire w) :
    controlInput q d env l = w.power.val := by
  have h₁ : (Block.redstoneWire w).is .redstone_block = false := rfl
  have h₂ : (Block.redstoneWire w).is .redstone_wire = true := rfl
  simp [controlInput, h, h₁, h₂, wirePower]

/-- **Only signal sources count at the side.** A block that is not a block of redstone, not
redstone dust and not a signal source gives nothing to the side of a comparator, whatever
power it receives itself: a powered solid block or a lit lamp at the side is not a side
input. -/
theorem controlInput_of_not_source (q : Pos) (d : Direction) (env : Env) (l : Level)
    (h₁ : (l.blockAt q).is .redstone_block = false) (h₂ : (l.blockAt q).is .redstone_wire = false)
    (h₃ : (l.blockAt q).attrs.signalSource = false) : controlInput q d env l = 0 := by
  simp [controlInput, h₁, h₂, h₃]

/-- A signal source at the side other than dust and the block of redstone counts with its
*direct* signal towards the comparator: a repeater or a comparator counts when it points at the
side, and then with its output. -/
theorem controlInput_of_source (q : Pos) (d : Direction) (env : Env) (l : Level)
    (h₁ : (l.blockAt q).is .redstone_block = false) (h₂ : (l.blockAt q).is .redstone_wire = false)
    (h₃ : (l.blockAt q).attrs.signalSource = true) :
    controlInput q d env l = l.directSignalAt env q d := by
  simp [controlInput, h₁, h₂, h₃]

/-- The side input is the stronger of the two sides. -/
theorem side_eq (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level) :
    side s p env l =
      max (controlInput (p.step (clockWise (facing s))) (clockWise (facing s)) env l)
        (controlInput (p.step (counterClockWise (facing s))) (counterClockWise (facing s)) env l) :=
  rfl

/-- With nothing that counts at either side, there is no side input. -/
theorem side_eq_zero (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (h₁ : controlInput (p.step (clockWise (facing s))) (clockWise (facing s)) env l = 0)
    (h₂ : controlInput (p.step (counterClockWise (facing s))) (counterClockWise (facing s)) env l
      = 0) : side s p env l = 0 := by
  simp [side, h₁, h₂]

/-! ### What the comparator reads at its back -/

/-- **A block that can be measured is measured.** If the block behind the comparator has an
analog output (a container, a cake, a composter, ...), the input is that measure, and the
redstone signal of the block is ignored. -/
theorem input_of_analog (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (h : (l.blockAt (p.step (facing s))).attrs.analog = true) :
    input s p env l =
      (env.block (l.blockAt (p.step (facing s)))).analogSignal l (p.step (facing s))
        (facing s).opposite := by
  simp [input, h]

/-- **Through one conductor.** If the block behind the comparator cannot be measured, is a
conductor and gives less than 15, and the block behind it can be measured, the input is the
measure of that second block, if no item frame hangs in it facing away from the comparator. -/
theorem input_through_conductor (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (h₁ : (l.blockAt (p.step (facing s))).attrs.analog = false)
    (h₂ : diodeInput s p env l < 15)
    (h₃ : (l.blockAt (p.step (facing s))).isConductor = true)
    (h₄ : (l.blockAt ((p.step (facing s)).step (facing s))).attrs.analog = true)
    (h₅ : getItemFrame l (facing s) ((p.step (facing s)).step (facing s)) = none) :
    input s p env l =
      (env.block (l.blockAt ((p.step (facing s)).step (facing s)))).analogSignal l
        ((p.step (facing s)).step (facing s)) (facing s).opposite := by
  simp [input, h₁, h₂, h₃, h₄, h₅]

/-- **An item frame behind one conductor.** If the block behind the comparator cannot be
measured, is a conductor and gives less than 15, and one item frame hangs in the block behind
it facing away from the comparator, in a block that cannot be measured itself, the input is
what the frame shows (`Entities.ItemFrame.analogOutput`): nothing for an empty frame, and
otherwise one more than the rotation of its item. -/
theorem input_of_frame (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (frame : Entities.ItemFrame)
    (h₁ : (l.blockAt (p.step (facing s))).attrs.analog = false)
    (h₂ : diodeInput s p env l < 15)
    (h₃ : (l.blockAt (p.step (facing s))).isConductor = true)
    (h₄ : (l.blockAt ((p.step (facing s)).step (facing s))).attrs.analog = false)
    (h₅ : getItemFrame l (facing s) ((p.step (facing s)).step (facing s)) = some frame) :
    input s p env l = frame.analogOutput := by
  simp [input, h₁, h₂, h₃, h₄, h₅]

/-- **A full signal is not looked through.** If the block behind the comparator cannot be
measured and gives 15 or more, the input is that signal, whatever stands behind the block. -/
theorem input_of_full (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (h₁ : (l.blockAt (p.step (facing s))).attrs.analog = false)
    (h₂ : 15 ≤ diodeInput s p env l) : input s p env l = diodeInput s p env l := by
  simp [input, h₁, Nat.not_lt.mpr h₂]

/-- **Only a conductor is looked through.** If the block behind the comparator cannot be
measured and is not a conductor (air, glass, dust, another comparator), the input is the
redstone signal, whatever stands behind the block. -/
theorem input_of_not_conductor (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (h₁ : (l.blockAt (p.step (facing s))).attrs.analog = false)
    (h₂ : (l.blockAt (p.step (facing s))).isConductor = false) :
    input s p env l = diodeInput s p env l := by
  simp [input, h₁, h₂]

/-- If neither the block behind the comparator can be measured nor the block after it, and no
item frame hangs in that block facing away from the comparator, the input is the redstone
signal (`diodeInput`). -/
theorem input_of_plain (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (h₁ : (l.blockAt (p.step (facing s))).attrs.analog = false)
    (h₂ : (l.blockAt ((p.step (facing s)).step (facing s))).attrs.analog = false)
    (h₃ : getItemFrame l (facing s) ((p.step (facing s)).step (facing s)) = none) :
    input s p env l = diodeInput s p env l := by
  simp [input, h₁, h₂, h₃]

/-! ### The output and `shouldTurnOn` -/

/-- **The comparator computes `computed`.** On any level without an item frame that the model
could not read, `ComparatorBlock.calculateOutputSignal` returns `computed mode input side below`
for the input and the side input the comparator reads, and leaves the level as it is. -/
theorem calculateOutputSignal_eq (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (hframes : hasUnreadItemFrame l = false) :
    calculateOutputSignal s p env l =
      (computed s.mode (input s p env l) (side s p env l) (sideBelow s p l), l) := by
  unfold calculateOutputSignal computed
  read_only [inputSignal_eq _ _ _ _ hframes, alternateSignal_eq, alternateBelow_eq]

/-- **The comparator computes `output`.** If moreover no stored output below zero stands at the
sides, `ComparatorBlock.calculateOutputSignal` returns `output mode input side`. With
`output_compare` and `output_subtract` this is the formula of the comparator for every
combination of signals. -/
theorem calculateOutputSignal_eq_output (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (hframes : hasUnreadItemFrame l = false) (hbelow : sideBelow s p l = 0) :
    calculateOutputSignal s p env l = (output s.mode (input s p env l) (side s p env l), l) := by
  rw [calculateOutputSignal_eq s p env l hframes, hbelow, computed_zero]

/-- The case distinction of `ComparatorBlock.shouldTurnOn` says whether `output` is positive. -/
theorem turnsOn_eq (mode : ComparatorMode) (input side : ℕ) :
    (if input = 0 then false
      else if input > side then true else decide (input = side) && decide (mode = .compare)) =
      decide (output mode input side ≠ 0) := by
  have key := output_ne_zero_iff mode input side
  by_cases h : output mode input side ≠ 0
  · obtain ⟨h0, h1⟩ := key.mp h
    rcases h1 with h1 | ⟨h1, h2⟩
    · simp [h, h0, h1]
    · subst h1 h2
      simp [h, h0]
  · have h' := mt key.mpr h
    by_cases h0 : input = 0
    · simp [h0]
    · have h1 : ¬ side < input := fun hlt => h' ⟨h0, .inl hlt⟩
      have h2 : ¬ (input = side ∧ mode = .compare) := fun hh => h' ⟨h0, .inr hh⟩
      simp only [h, h0, h1, ↓reduceIte, decide_false, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      tauto

/-- **The comparator is on exactly when its output is not zero.** `ComparatorBlock.shouldTurnOn`
only reads the level, and says whether `output mode input side` is positive. -/
theorem shouldTurnOn_eq (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (hframes : hasUnreadItemFrame l = false) :
    shouldTurnOn s p env l =
      (decide (output s.mode (input s p env l) (side s p env l) ≠ 0), l) := by
  rw [← turnsOn_eq]
  unfold shouldTurnOn
  read_only [inputSignal_eq _ _ _ _ hframes, alternateSignal_eq]

/-! ### Attribute lemmas -/

/-- A comparator gives a signal only to the block in front of it (the direction `d` points from
that block back to the comparator, which is the comparator's `facing`): its stored output while
it is powered. -/
theorem signal_comparator (s : Blocks.Comparator) (l : Level) (p : Pos) (d : Direction) :
    (comparator s).signal l p d =
      if s.facing.toDirection = d ∧ s.powered = true then outputSignal l p else 0 := by
  change (if s.facing.toDirection = d then (if s.powered then outputSignal l p else 0) else 0) = _
  by_cases h : s.facing.toDirection = d <;> by_cases h' : s.powered = true <;> simp [h, h']

/-- The direct signal of a comparator is its signal: what stands in front of a comparator is
powered strongly, and a comparator that points at the side of another one is a side input. -/
theorem directSignal_comparator (s : Blocks.Comparator) :
    (comparator s).directSignal = (comparator s).signal := rfl

/-- A comparator that is not powered gives no signal. -/
theorem signal_comparator_of_unpowered (s : Blocks.Comparator) (l : Level) (p : Pos)
    (d : Direction) (h : s.powered = false) : (comparator s).signal l p d = 0 := by
  simp [signal_comparator, h]

/-! ### The delay -/

/-- The value of `DiodeBlock.shouldPrioritize`: the block in front of the comparator is a
repeater or a comparator that does not face it. -/
def prioritize (s : Blocks.Comparator) (p : Pos) (l : Level) : Bool :=
  (diodeFacing? (l.blockAt (p.step (facing s).opposite))).any (· ≠ (facing s).opposite)

/-- `DiodeBlock.shouldPrioritize` only reads the level, and returns `prioritize`. -/
theorem shouldPrioritize_eq (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level) :
    shouldPrioritize s p env l = (prioritize s p l, l) := by
  unfold shouldPrioritize prioritize
  read_only []

/-- The priority with which `checkTickOnNeighbor` schedules the tick of the comparator: `high`
in front of a diode that does not face it, `normal` otherwise. -/
def tickPriority (s : Blocks.Comparator) (p : Pos) (l : Level) : TickPriority :=
  if prioritize s p l then .high else .normal

/-- **The delay of a comparator is two game ticks.** Let no tick of the comparator at `p` be
collected for the current game tick or waiting, and let the comparator be out of date: the
output stored in its block entity is not what it computes (`computed`, which is
`output mode input side` unless the sides hold stored outputs below zero) or is below zero
itself, or its `powered` property is not whether `output mode input side` is positive. Then a
neighbour update makes it schedule exactly one tick, due two game ticks after the current game
time, and changes nothing else in the level but the counter that orders the ticks. That tick
is what changes the output (`refreshOutputState`). -/
theorem checkTickOnNeighbor_schedules (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (hframes : hasUnreadItemFrame l = false)
    (hwill : l.willTickThisTick p .comparator = false)
    (hsched : l.hasScheduledTick p .comparator = false)
    (hne : computed s.mode (input s p env l) (side s p env l) (sideBelow s p l) ≠
        outputSignal l p ∨
      outputBelow l p ≠ 0 ∨
      s.powered ≠ decide (output s.mode (input s p env l) (side s p env l) ≠ 0)) :
    checkTickOnNeighbor s p env l =
      ((), { l with
        subTickCount := l.subTickCount + 1
        ticks := l.ticks ++
          [⟨p, .comparator, l.gameTime + 2, tickPriority s p l, l.subTickCount⟩] }) := by
  have hsched' : Level.hasScheduledTick { l with subTickCount := l.subTickCount + 1 } p
      .comparator = false := hsched
  have hne' : (computed s.mode (input s p env l) (side s p env l) (sideBelow s p l) !=
        outputSignal l p ||
      outputBelow l p != 0 ||
      s.powered != decide (output s.mode (input s p env l) (side s p env l) ≠ 0)) = true := by
    simp only [Bool.or_eq_true, bne_iff_ne]
    rcases hne with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  unfold checkTickOnNeighbor tickPriority
  read_only [calculateOutputSignal_eq _ _ _ _ hframes, shouldTurnOn_eq _ _ _ _ hframes,
    shouldPrioritize_eq, Level.scheduleTick,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hwill, hne', hsched',
    Bool.not_false, Bool.false_eq_true, ↓reduceIte]

/-- **A comparator that is up to date does nothing**: if the stored output is what the
comparator computes and not below zero, and `powered` says whether `output mode input side` is
positive, a neighbour update leaves the level as it is. -/
theorem checkTickOnNeighbor_of_agrees (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (hframes : hasUnreadItemFrame l = false)
    (hout : computed s.mode (input s p env l) (side s p env l) (sideBelow s p l) = outputSignal l p)
    (hbelow : outputBelow l p = 0)
    (hon : s.powered = decide (output s.mode (input s p env l) (side s p env l) ≠ 0)) :
    checkTickOnNeighbor s p env l = ((), l) := by
  have h : (computed s.mode (input s p env l) (side s p env l) (sideBelow s p l) !=
        outputSignal l p ||
      outputBelow l p != 0 ||
      s.powered != decide (output s.mode (input s p env l) (side s p env l) ≠ 0)) = false := by
    rw [← hon, hout, hbelow]
    simp
  unfold checkTickOnNeighbor
  read_only [calculateOutputSignal_eq _ _ _ _ hframes, shouldTurnOn_eq _ _ _ _ hframes, h,
    Bool.false_eq_true, ↓reduceIte]

/-- While a tick of the comparator is still to run in the current game tick, a neighbour
update does nothing: the tick that is about to run will read the inputs itself. -/
theorem checkTickOnNeighbor_of_willTick (s : Blocks.Comparator) (p : Pos) (env : Env) (l : Level)
    (hwill : l.willTickThisTick p .comparator = true) :
    checkTickOnNeighbor s p env l = ((), l) := by
  unfold checkTickOnNeighbor
  read_only [hwill, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

end Redstone.Component.Comparator
