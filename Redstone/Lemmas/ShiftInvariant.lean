import Redstone.Lemmas.ShiftInvariant.Basic
import Redstone.Lemmas.ShiftInvariant.Torch
import Redstone.Lemmas.ShiftInvariant.Diode
import Redstone.Lemmas.ShiftInvariant.Dust
import Redstone.Lemmas.ShiftInvariant.Simple
import Redstone.Lemmas.ShiftInvariant.Piston

/-!
# A game tick commutes with the time shift

A clock never rests, so what `Redstone/Proof` can check about it is a *cycle certificate*
(`Rules.Cycle`): after one period the level is itself, moved on in time (`Level.shift`). That
the clock then repeats for ever needs one more fact (`Rules.periodic_of_shiftInvariant`): a
game tick does the same thing to a level and to the level moved on in time. This file proves
that fact for a class of levels, and with it that the clocks of that class run for ever.

## The class of levels

`ShiftInvariant.Calm`. Every block is one of (`ShiftInvariant.allowed`):

* a block without properties whose behaviour is that of `BlockBehaviour` itself, with no block
  entity and nothing but its loot to leave (`ShiftInvariant.plainOK`: air, stone, glass and
  some two hundred other blocks), or the block of redstone;
* a log or another pillar, glazed terracotta, a hay bale;
* a repeater, a redstone torch (on the floor or on a wall), redstone dust, a comparator, an
  observer, a redstone lamp, a lever, a button, a copper bulb, a note block;
* a piston or a sticky piston, a piston head, a block that a piston is moving.

Every block entity is that of a comparator, or that of a moving block that holds an allowed
block (`ShiftInvariant.beOK`); and the level has no entity, no scheduled fluid tick, no random
ticks and no drops (the game rule `block_drops` is off, as it is in a level built without
saying otherwise). `ShiftInvariant.calm` is the decidable form, for a level between two game
ticks (`Calm.of_calm`); a checkpoint is shown to be calm by `Calm.of_calm (by circuit_decide)`.

## The theorems

**A game tick** (`ShiftInvariant.step_shift`): for a calm level `l` and any `dt` and `dc`,
`rules.step (l.shift dt dc) = (rules.step l).shift dt dc`, and `rules.step l` is calm again.

**Up to the random number generator** (`ShiftInvariant.step_upToRandom`): for a calm level `l`
and *any* state `g` of the random number generator, `rules.step ((l.shift dt dc).withRandom g)`
is `((rules.step l).shift dt dc).withRandom g'` for some `g'`. The allowed blocks draw random
numbers (a piston for the pitch of its sound, a note block for the seed of its sound, a block
that breaks for the place of its drops) and drop them: nothing they do depends on the state of
the generator. This is the hypothesis of `Rules.periodic_upToRandom`. Both are instances of
`step_shiftR`.

**Clocks for ever.** With a cycle certificate `Rules.Cycle`: `steps_cycle`, `steps_cycle_mod`,
`blockAt_steps_cycle`, `blocksAt_steps_cycle`, `dustPower_steps_cycle`,
`blockEntities_steps_cycle`, `overflow_steps_cycle`, and `steps_cycle_take`, which reads the
level after `n` game ticks off the run the certificate was taken from. With a certificate
`Rules.CycleUpToRandom` (a clock with pistons): `steps_cycleUpToRandom`,
`steps_cycleUpToRandom_mod`, `steps_cycleUpToRandom_take`, `blockAt_steps_cycleUpToRandom`,
`blocksAt_steps_cycleUpToRandom`, `overflow_steps_cycleUpToRandom`. In both cases: after `n`
game ticks the level is the level after `n % period` game ticks, moved on in time, for every
`n`; in the second case up to the state of the random number generator, about which nothing
is said.

**Runs with inputs** (`commutes_runSchedule`, `runSchedule_shift`, `runSchedule_upToRandom`):
the same commutation for a whole schedule whose inputs use a block with an empty hand, set an
allowed block or destroy a block (`inputOK`). With it a circuit that is driven by a periodic
input repeats for ever (`runSchedule_cycle`, `runSchedule_cycleUpToRandom`): if one round of
the input takes the level to itself, moved on in time, every later round does what the first
did.

The files `Forever*.lean` of `Redstone/Theorems/Clock`, `Observer`, `PistonBasic` and `Memory`,
and `Clock/RepeaterRing.lean` and `Clock/TorchRepeater.lean`, use these.

## How it is proved

`Redstone/Lemmas/ShiftInvariant/Basic.lean` has the framework and everything a game tick does
that is not the reaction of one block; `Torch.lean`, `Diode.lean` (repeater and comparator),
`Dust.lean`, `Simple.lean` (lamp, copper bulb, lever, button, observer, note block) and
`Piston.lean` have the reactions of the components, a `BehOK` for each; this file puts them
together:

* every allowed block has a behaviour whose reactions commute with the shift (`behOK_rules`);
* the environment of the rules is good at every nesting depth (`envOK_rules`), by induction
  on the depth;
* so a game tick commutes with the shift (`step_shiftR`), and so does an input
  (`commutes_input`).

What the shift changes is the game time, the due time and the order of every scheduled tick,
the counter the order is drawn from, and the times on the torches' burn-out list. The model
reads these in few places: the collection of the due ticks (`ScheduledTickOf.dueInOrder`,
which compares due times with the game time and orders with each other),
`Level.scheduleTick`, and the burn-out list of the torch. Nothing else looks at them.

## What is left out, and what is in the way

* **Hoppers and containers, in a level of this class.** For a level with a hopper
  `step_shift` is false as it stands: the ticker of a hopper writes the game time into its
  block entity at every game tick (`Component.Hopper.pushItemsTick`, the field
  `tickedGameTime`), and `Level.shift` leaves block entities alone. The shift that fits is
  `Level.shiftStamped`, which moves the stamps too, and the commutation with it **is proved
  for levels of hoppers, chests, barrels, droppers and dispensers** among blocks that do
  nothing (`ShiftInvariant.Depot`, in `Redstone/Lemmas/ShiftInvariant/Hopper.lean`, on the
  two-sided framework of `Redstone/Lemmas/ShiftInvariant/Container.lean`): a clock of
  hoppers runs for ever (`Hopper/ForeverBounce.lean`, `Hopper/ForeverRing.lean`). It is
  **not** proved for a level in which a block of the class of this file reacts while there
  are containers (a scheduled tick of a repeater, a comparator that is told of an item).
  The reason is not the two-sided comparison but the invariant: the class would have
  to protect the cells of the containers (a container that is overwritten drops its
  contents as entities), and at the bound of the nesting depth `Behaviour.exhausted`
  replaces a block by a copy of its neighbour, so no such class is kept at depth zero. The
  top of `Hopper.lean` has the argument in full. `ContainerSignal/HopperClock.lean` (hoppers,
  comparators, pistons) and the item sorter therefore keep their bounded statements.
* **Droppers and dispensers that fire.** Not proved, for the same reason. Besides, a dropper
  or dispenser with more than one filled slot chooses the slot by a random number
  (`DispenserBlockEntity.getRandomSlot`): what it does depends on the state of the
  generator, so for it only the exact statement can hold, and a clock that has such a
  dropper *and* a piston has neither.
* **A comparator that measures a container.** The comparator is covered; the container it
  reads is not an allowed block. What it reads from an allowed block with a measure (a copper
  bulb) is covered, and that the signal of a container does not depend on the time stamps is
  `redstoneSignalAt_shiftStamped` in `Hopper.lean`; the level with both is not covered.
* **A piston that moves an entity**, and every level with an entity: a calm level has none.
  So no dropped items either: the game rule `block_drops` has to be off, or a block that
  breaks would add an item entity.
* Blocks that read the clocks in a way the shift does not follow (the daylight detector, the
  sculk sensor with its vibration times, the command block), blocks with a fluid, rails,
  doors, pressure plates, and every block not named above. Slime and honey blocks are among
  them, so a piston of a calm level moves no structure that sticks together.
* Inputs other than those of `inputOK`: using an item on a block, adding or removing an
  entity.
-/

namespace Redstone

namespace ShiftInvariant

open Level

section Rules

variable {m : Bool} {dt dc : ℕ}

/-- An allowed block without properties is the block of redstone or has the behaviour of
`BlockBehaviour` itself. -/
theorem behOK_plain {i : Blocks.Plain.Id} (h : plainOK i = true) :
    BehOK m dt dc (rules.block (.plain i)) := by
  cases i <;> first
    | exact absurd h Bool.false_ne_true
    | exact behOK_inert rfl
    | exact behOK_poweredBlock rfl

/-- **Every allowed block has a behaviour whose reactions commute with the shift.** -/
theorem behOK_rules {b : Block} (h : allowed b = true) : BehOK m dt dc (rules.block b) := by
  cases b
  case plain i => exact behOK_plain h
  case rotatedPillar i s => exact behOK_inert h
  case glazedTerracotta i s => exact behOK_inert h
  case hay s => exact behOK_inert h
  case repeater s => exact behOK_repeater s
  case redstoneTorch s => exact behOK_torch (.floor s)
  case redstoneWallTorch s => exact behOK_torch (.wall s)
  case redstoneWire s => exact behOK_dust s
  case comparator s => exact behOK_comparator s
  case observer s => exact behOK_observer s
  case redstoneLamp s => exact behOK_lamp s
  case lever s => exact behOK_lever s
  case button i s => exact behOK_button i s
  case copperBulb i s =>
    exact behOK_bulb (mk := fun lit powered => .copperBulb i ⟨lit, powered⟩) (fun _ _ => rfl)
      s.lit s.powered
  case weatheringCopperBulb i s =>
    exact behOK_bulb (mk := fun lit powered => .weatheringCopperBulb i ⟨lit, powered⟩)
      (fun _ _ => rfl) s.lit s.powered
  case note s => exact behOK_note s
  case pistonBase i s => exact behOK_pistonBase i s
  case pistonHead s => exact behOK_pistonHead s
  case movingPiston s => exact behOK_movingPiston s
  all_goals exact absurd h Bool.false_ne_true

/-- **The environment of the rules, at any nesting depth, is good.** -/
theorem envOK_rules (depth : ℕ) : EnvOK m dt dc (rules.env depth) := by
  induction depth with
  | zero =>
    exact ⟨fun b hb => hooksOK_exhausted (behOK_rules hb),
      fun _ _ _ _ g hl hg => ⟨⟨rfl, trivial⟩, ⟨g, hg, rfl⟩, hl⟩⟩
  | succ depth ih =>
    refine ⟨fun b hb => ?_, fun n p c => onGameEvent_inv n p c _ ih⟩
    change HooksOK m dt dc (b.pinned fun b => (rules.block b).close (rules.env depth))
    rw [Block.pinned_eq]
    exact hooksOK_close (behOK_rules hb) ih

end Rules

/-! ### The theorem -/

section Main

variable {dt dc : ℕ}

attribute [local irreducible] Level.tick Rules.env maxDepth

/-- A game tick, as the state transformer the lemmas are about. -/
theorem step_eq (l : Level) :
    rules.step l = (run (Level.tick.run (rules.env maxDepth)) l).2 := rfl

/-- **A game tick commutes with the time shift on calm levels, and keeps them calm**, in
either mode: with `m = false` and `g` the generator of `l`, the generator afterwards is that of
`rules.step l`; with `m = true`, `g` is any state. -/
theorem step_shiftR {m : Bool} {l : Level} (hl : Calm l) (g : JavaRandom)
    (hg : m = false → g = l.random) :
    (∃ g', (m = false → g' = (rules.step l).random) ∧
      rules.step (l.shiftR dt dc g) = (rules.step l).shiftR dt dc g') ∧ Calm (rules.step l) := by
  rw [step_eq, step_eq]
  exact (tick_inv (rules.env maxDepth) (envOK_rules maxDepth) l g hl hg).2

/-- **A game tick commutes with the time shift on calm levels, and keeps them calm.** -/
theorem step_shift {l : Level} (hl : Calm l) :
    rules.step (l.shift dt dc) = (rules.step l).shift dt dc ∧ Calm (rules.step l) := by
  obtain ⟨⟨g', hg', h⟩, hc⟩ :=
    step_shiftR (m := false) (dt := dt) (dc := dc) hl l.random fun _ => rfl
  rw [hg' rfl] at h
  exact ⟨h, hc⟩

/-- **A game tick commutes with the time shift on calm levels up to the state of the random
number generator, whatever that state is.** -/
theorem step_upToRandom {l : Level} (hl : Calm l) (g : JavaRandom) :
    ∃ g', rules.step ((l.shift dt dc).withRandom g) =
      ((rules.step l).shift dt dc).withRandom g' := by
  obtain ⟨⟨g', -, h⟩, -⟩ :=
    step_shiftR (m := true) (dt := dt) (dc := dc) hl g fun h => nomatch h
  exact ⟨g', h⟩

/-- A game tick of a calm level gives a calm level. -/
theorem calm_step {l : Level} (hl : Calm l) : Calm (rules.step l) :=
  (step_shift (dt := 0) (dc := 0) hl).2

/-- Any number of game ticks of a calm level gives a calm level. -/
theorem calm_steps {l : Level} (hl : Calm l) (n : ℕ) : Calm (rules.steps n l) := by
  induction n with
  | zero => exact hl
  | succ n ih =>
    rw [Rules.steps_add]
    exact calm_step ih

/-- A calm level has no hopper, so the shift that also moves the time stamps of the hoppers
is the plain shift. -/
theorem shiftStamped_eq_shift {l : Level} (hl : Calm l) (dt dc : ℕ) :
    l.shiftStamped dt dc = l.shift dt dc := by
  have hm : l.blockEntities.map (BlockEntity.shiftStamp dt) = l.blockEntities := by
    ext q
    rw [PosMap.map_apply]
    cases hq : l.blockEntities q with
    | none => rfl
    | some be =>
      have hbe := hl.bes hq
      cases be <;> first | rfl | exact absurd hbe Bool.false_ne_true
  unfold Level.shiftStamped
  rw [hm]
  rfl

/-! ### Clocks with a certificate `Rules.Cycle` -/

/-- **A clock of calm levels runs for ever.** If `period` game ticks take the calm level `l`
to itself, shifted (a cycle certificate), then `k` periods take it to itself shifted `k`
times, for every `k`. -/
theorem steps_cycle {l : Level} {period dc : ℕ} (hc : rules.Cycle l period dc) (hl : Calm l)
    (k : ℕ) : rules.steps (k * period) l = l.shift (k * period) (k * dc) :=
  rules.periodic_of_shiftInvariant hc (fun i _ _ => (step_shift (calm_steps hl i)).1) k

/-- **A clock of calm levels after any number of game ticks**: the level after `n` game ticks
is the level after `n % period` game ticks, moved on in time by the whole periods. -/
theorem steps_cycle_mod {l : Level} {period dc : ℕ} (hc : rules.Cycle l period dc)
    (hl : Calm l) (hp : 0 < period) (n : ℕ) :
    rules.steps n l =
      (rules.steps (n % period) l).shift ((n / period) * period) ((n / period) * dc) := by
  have hinv : ∀ i < period, ∀ k, rules.step ((rules.steps i l).shift (k * period) (k * dc)) =
      (rules.step (rules.steps i l)).shift (k * period) (k * dc) :=
    fun i _ _ => (step_shift (calm_steps hl i)).1
  have h : rules.steps ((n / period) * period + n % period) l =
      (rules.steps (n % period) l).shift ((n / period) * period) ((n / period) * dc) := by
    rw [Rules.steps_add, rules.periodic_of_shiftInvariant hc hinv,
      rules.steps_shift_of_shiftInvariant (fun i hi => hinv i hi (n / period)) (n % period)
        (Nat.le_of_lt (Nat.mod_lt n hp))]
  rwa [Nat.div_add_mod'] at h

/-- **The blocks of a clock of calm levels repeat for ever**: the block at `p` after `n` game
ticks is the block after `n % period` game ticks. -/
theorem blockAt_steps_cycle {l : Level} {period dc : ℕ} (hc : rules.Cycle l period dc)
    (hl : Calm l) (hp : 0 < period) (n : ℕ) (p : Pos) :
    (rules.steps n l).blockAt p = (rules.steps (n % period) l).blockAt p := by
  rw [steps_cycle_mod hc hl hp n, Level.blockAt_shift]

/-- The blocks at a list of positions of a clock of calm levels repeat for ever. -/
theorem blocksAt_steps_cycle {l : Level} {period dc : ℕ} (hc : rules.Cycle l period dc)
    (hl : Calm l) (hp : 0 < period) (n : ℕ) (ps : List Pos) :
    (rules.steps n l).blocksAt ps = (rules.steps (n % period) l).blocksAt ps := by
  rw [steps_cycle_mod hc hl hp n]
  rfl

/-- The power of the dust of a clock of calm levels repeats for ever. -/
theorem dustPower_steps_cycle {l : Level} {period dc : ℕ} (hc : rules.Cycle l period dc)
    (hl : Calm l) (hp : 0 < period) (n : ℕ) (p : Pos) :
    (rules.steps n l).dustPower p = (rules.steps (n % period) l).dustPower p := by
  rw [steps_cycle_mod hc hl hp n]
  rfl

/-- The block entities of a clock of calm levels (the outputs its comparators store) repeat
for ever. -/
theorem blockEntities_steps_cycle {l : Level} {period dc : ℕ} (hc : rules.Cycle l period dc)
    (hl : Calm l) (hp : 0 < period) (n : ℕ) :
    (rules.steps n l).blockEntities = (rules.steps (n % period) l).blockEntities := by
  rw [steps_cycle_mod hc hl hp n, Level.blockEntities_shift]

/-- A clock of calm levels never reaches a bound of the model, if it does not in one period. -/
theorem overflow_steps_cycle {l : Level} {period dc : ℕ} (hc : rules.Cycle l period dc)
    (hl : Calm l) (hp : 0 < period) (n : ℕ) :
    (rules.steps n l).overflow = (rules.steps (n % period) l).overflow := by
  rw [steps_cycle_mod hc hl hp n, Level.overflow_shift]

/-! ### Clocks with a certificate `Rules.CycleUpToRandom` -/

/-- **A clock of calm levels with a certificate up to the random number generator runs for
ever**: `i` game ticks after `k` periods the level is the level `i` game ticks into the first
period, shifted `k` times, up to the state of the generator. -/
theorem steps_cycleUpToRandom {l : Level} {period dc : ℕ}
    (hc : rules.CycleUpToRandom l period dc) (hl : Calm l) (k i : ℕ) (hi : i ≤ period) :
    ∃ g, rules.steps (k * period + i) l =
      ((rules.steps i l).shift (k * period) (k * dc)).withRandom g := by
  obtain ⟨g, h⟩ := rules.periodic_upToRandom hc (fun k i _ g => by
    have hci := calm_steps hl i
    rw [shiftStamped_eq_shift hci, shiftStamped_eq_shift (calm_step hci)]
    exact step_upToRandom hci g) k i hi
  rw [shiftStamped_eq_shift (calm_steps hl i)] at h
  exact ⟨g, h⟩

/-- The level of such a clock after any number of game ticks. -/
theorem steps_cycleUpToRandom_mod {l : Level} {period dc : ℕ}
    (hc : rules.CycleUpToRandom l period dc) (hl : Calm l) (hp : 0 < period) (n : ℕ) :
    ∃ g, rules.steps n l =
      ((rules.steps (n % period) l).shift ((n / period) * period)
        ((n / period) * dc)).withRandom g := by
  have h := steps_cycleUpToRandom hc hl (n / period) (n % period)
    (Nat.le_of_lt (Nat.mod_lt n hp))
  rwa [Nat.div_add_mod'] at h

/-- The blocks of a clock of calm levels with a certificate up to the random number generator
repeat for ever. -/
theorem blockAt_steps_cycleUpToRandom {l : Level} {period dc : ℕ}
    (hc : rules.CycleUpToRandom l period dc) (hl : Calm l) (hp : 0 < period) (n : ℕ)
    (p : Pos) : (rules.steps n l).blockAt p = (rules.steps (n % period) l).blockAt p := by
  obtain ⟨g, h⟩ := steps_cycleUpToRandom_mod hc hl hp n
  rw [h]
  rfl

/-- The blocks at a list of positions of such a clock repeat for ever. -/
theorem blocksAt_steps_cycleUpToRandom {l : Level} {period dc : ℕ}
    (hc : rules.CycleUpToRandom l period dc) (hl : Calm l) (hp : 0 < period) (n : ℕ)
    (ps : List Pos) :
    (rules.steps n l).blocksAt ps = (rules.steps (n % period) l).blocksAt ps := by
  obtain ⟨g, h⟩ := steps_cycleUpToRandom_mod hc hl hp n
  rw [h]
  rfl

/-- Such a clock never reaches a bound of the model, if it does not in one period. -/
theorem overflow_steps_cycleUpToRandom {l : Level} {period dc : ℕ}
    (hc : rules.CycleUpToRandom l period dc) (hl : Calm l) (hp : 0 < period) (n : ℕ) :
    (rules.steps n l).overflow = (rules.steps (n % period) l).overflow := by
  obtain ⟨g, h⟩ := steps_cycleUpToRandom_mod hc hl hp n
  rw [h]
  rfl

/-! ### Reading the period off the checkpoints of a run -/

/-- No input in the game ticks `k + 1` to `k + m` of a schedule: then none in a shorter
stretch from `k`. -/
theorem idleBetween_of_le {s : Schedule} {k m i : ℕ} (h : s.idleBetween k m = true)
    (hi : i ≤ m) : s.idleBetween k i = true := by
  simp only [Schedule.idleBetween, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  obtain ⟨hlen, hall⟩ := h
  refine ⟨by omega, fun x hx => hall x ?_⟩
  have e : ∀ j, (s.take (k + j)).drop k = (s.drop k).take j := fun j => by
    rw [List.drop_take, Nat.add_sub_cancel_left]
  rw [e] at hx ⊢
  have e' : (s.drop k).take i = ((s.drop k).take m).take i := by
    rw [List.take_take, Nat.min_eq_left hi]
  rw [e'] at hx
  exact List.mem_of_mem_take hx

/-- The level `i` game ticks after game tick `k` of a run is the level after game tick `k + i`
of the run, while no input arrives. -/
theorem steps_take {s : Schedule} {k m : ℕ} (l : Level) (h : s.idleBetween k m = true) {i : ℕ}
    (hi : i ≤ m) :
    rules.steps i (rules.runSchedule (s.take k) l) = rules.runSchedule (s.take (k + i)) l :=
  Rules.steps_of_runs rfl rfl (idleBetween_of_le h hi)

/-- **A clock of calm levels, read off its run.** If the certificate starts after game tick
`k` of a schedule that has no input in the period after it, the level `n` game ticks later is
the level after game tick `k + n % period` of the run, moved on in time by the whole
periods. -/
theorem steps_cycle_take {s : Schedule} {c : Level} {k period dc : ℕ}
    (hc : rules.Cycle (rules.runSchedule (s.take k) c) period dc)
    (hl : Calm (rules.runSchedule (s.take k) c)) (hp : 0 < period)
    (hidle : s.idleBetween k period = true) (n : ℕ) :
    rules.steps n (rules.runSchedule (s.take k) c) =
      (rules.runSchedule (s.take (k + n % period)) c).shift ((n / period) * period)
        ((n / period) * dc) := by
  rw [steps_cycle_mod hc hl hp n, steps_take c hidle (Nat.le_of_lt (Nat.mod_lt n hp))]

/-- The same for a certificate up to the random number generator. -/
theorem steps_cycleUpToRandom_take {s : Schedule} {c : Level} {k period dc : ℕ}
    (hc : rules.CycleUpToRandom (rules.runSchedule (s.take k) c) period dc)
    (hl : Calm (rules.runSchedule (s.take k) c)) (hp : 0 < period)
    (hidle : s.idleBetween k period = true) (n : ℕ) :
    ∃ g, rules.steps n (rules.runSchedule (s.take k) c) =
      ((rules.runSchedule (s.take (k + n % period)) c).shift ((n / period) * period)
        ((n / period) * dc)).withRandom g := by
  obtain ⟨g, h⟩ := steps_cycleUpToRandom_mod hc hl hp n
  rw [steps_take c hidle (Nat.le_of_lt (Nat.mod_lt n hp))] at h
  exact ⟨g, h⟩

end Main

/-! ### Runs with inputs

A circuit that is driven from outside (a lever that is switched, a button that is pressed) is
not a clock: it repeats because its input does. The same commutation holds for a whole run
with inputs, as long as the inputs are ones the lemmas cover (`inputOK`: a block is used with
an empty hand, an allowed block is set, a block is destroyed). -/

section Inputs

attribute [local irreducible] Rules.env maxDepth

/-- `f` commutes with the shift on calm levels and keeps them calm, in the mode `m`. -/
def Commutes (m : Bool) (dt dc : ℕ) (f : Level → Level) : Prop :=
  ∀ l g, Calm l → (m = false → g = l.random) →
    (∃ g', (m = false → g' = (f l).random) ∧ f (l.shiftR dt dc g) = (f l).shiftR dt dc g') ∧
      Calm (f l)

variable {m : Bool} {dt dc : ℕ}

theorem Commutes.comp {f f' : Level → Level} (hf : Commutes m dt dc f)
    (hf' : Commutes m dt dc f') : Commutes m dt dc fun l => f' (f l) := by
  intro l g hl hg
  obtain ⟨⟨g₁, hg₁, h₁⟩, hc₁⟩ := hf l g hl hg
  obtain ⟨⟨g₂, hg₂, h₂⟩, hc₂⟩ := hf' (f l) g₁ hc₁ hg₁
  exact ⟨⟨g₂, hg₂, (congrArg f' h₁).trans h₂⟩, hc₂⟩

theorem Commutes.foldl {α : Type} {f : Level → α → Level} {xs : List α}
    (h : ∀ x ∈ xs, Commutes m dt dc fun l => f l x) :
    Commutes m dt dc fun l => xs.foldl f l := by
  induction xs with
  | nil => exact fun l g hl hg => ⟨⟨g, hg, rfl⟩, hl⟩
  | cons x xs ih =>
    exact Commutes.comp (h x (List.mem_cons_self ..)) (ih fun y hy =>
      h y (List.mem_cons_of_mem _ hy))

theorem commutes_step : Commutes m dt dc rules.step := fun _ g hl hg => step_shiftR hl g hg

/-- An input, as the state transformer the lemmas are about. -/
theorem input_eq (i : Input) (l : Level) :
    rules.input i l = (run (i.apply.run (rules.env maxDepth)) l).2 := rfl

theorem commutes_input {i : Input} (hi : inputOK i = true) :
    Commutes m dt dc (rules.input i) := by
  intro l g hl hg
  rw [input_eq, input_eq]
  exact (apply_inv hi (rules.env maxDepth) (envOK_rules maxDepth) l g hl hg).2

/-- Every input of the schedule is one the lemmas cover. -/
def scheduleOK (s : Schedule) : Bool := s.all fun is => is.all inputOK

theorem scheduleOK_append {s t : Schedule} (hs : scheduleOK s = true) (ht : scheduleOK t = true) :
    scheduleOK (s ++ t) = true := by
  unfold scheduleOK at hs ht ⊢
  rw [List.all_append, hs, ht]
  rfl

theorem scheduleOK_repeat {s : Schedule} (hs : scheduleOK s = true) (k : ℕ) :
    scheduleOK (List.replicate k s).flatten = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact scheduleOK_append hs ih

theorem scheduleOK_take {s : Schedule} (hs : scheduleOK s = true) (j : ℕ) :
    scheduleOK (s.take j) = true := by
  unfold scheduleOK at hs ⊢
  rw [List.all_eq_true] at hs ⊢
  exact fun is his => hs is (List.mem_of_mem_take his)

theorem commutes_stepWith {is : List Input} (h : is.all inputOK = true) :
    Commutes m dt dc (rules.stepWith is) :=
  Commutes.comp (f := fun l => is.foldl (fun l i => rules.input i l) l)
    (Commutes.foldl fun i hi => commutes_input (List.all_eq_true.1 h i hi)) commutes_step

/-- **A run with inputs commutes with the time shift on calm levels**, in either mode. -/
theorem commutes_runSchedule {s : Schedule} (hs : scheduleOK s = true) :
    Commutes m dt dc (rules.runSchedule s) :=
  Commutes.foldl fun is his => commutes_stepWith (List.all_eq_true.1 hs is his)

end Inputs

section Driven

variable {dt dc : ℕ}

/-- **A run with inputs commutes with the time shift on calm levels, and keeps them calm.** -/
theorem runSchedule_shift {s : Schedule} (hs : scheduleOK s = true) {l : Level} (hl : Calm l) :
    rules.runSchedule s (l.shift dt dc) = (rules.runSchedule s l).shift dt dc ∧
      Calm (rules.runSchedule s l) := by
  obtain ⟨⟨g', hg', h⟩, hc⟩ :=
    commutes_runSchedule (m := false) (dt := dt) (dc := dc) hs l l.random hl fun _ => rfl
  rw [hg' rfl] at h
  exact ⟨h, hc⟩

/-- The same up to the state of the random number generator, whatever that state is. -/
theorem runSchedule_upToRandom {s : Schedule} (hs : scheduleOK s = true) {l : Level}
    (hl : Calm l) (g : JavaRandom) :
    ∃ g', rules.runSchedule s ((l.shift dt dc).withRandom g) =
      ((rules.runSchedule s l).shift dt dc).withRandom g' := by
  obtain ⟨⟨g', -, h⟩, -⟩ :=
    commutes_runSchedule (m := true) (dt := dt) (dc := dc) hs l g hl fun h => nomatch h
  exact ⟨g', h⟩

/-- **A circuit under a periodic input, for ever.** If the schedule `s` takes the calm level
`l` to itself, moved on in time, then `k` rounds of `s` followed by any schedule `t` take `l`
to where `t` alone takes it, moved on in time `k` times: what the circuit does in a later
round of the input is what it does in the first. -/
theorem runSchedule_cycle {s : Schedule} (hs : scheduleOK s = true) {l : Level} (hl : Calm l)
    (hc : rules.runSchedule s l = l.shift dt dc) (k : ℕ) {t : Schedule}
    (ht : scheduleOK t = true) :
    rules.runSchedule ((List.replicate k s).flatten ++ t) l =
      (rules.runSchedule t l).shift (k * dt) (k * dc) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, Rules.runSchedule_append, hc,
      (runSchedule_shift (scheduleOK_append (scheduleOK_repeat hs k) ht) hl).1, ih,
      Level.shift_shift, Nat.succ_mul, Nat.succ_mul]

/-- The same for a schedule that takes the level to itself up to the state of the random number
generator (a circuit with pistons). -/
theorem runSchedule_cycleUpToRandom {s : Schedule} (hs : scheduleOK s = true) {l : Level}
    (hl : Calm l) (hc : ∃ g, rules.runSchedule s l = (l.shift dt dc).withRandom g) (k : ℕ)
    {t : Schedule} (ht : scheduleOK t = true) :
    ∃ g, rules.runSchedule ((List.replicate k s).flatten ++ t) l =
      ((rules.runSchedule t l).shift (k * dt) (k * dc)).withRandom g := by
  induction k with
  | zero => exact ⟨(rules.runSchedule t l).random, by simp⟩
  | succ k ih =>
    obtain ⟨g₀, h₀⟩ := hc
    obtain ⟨g₁, h₁⟩ := ih
    obtain ⟨g₂, h₂⟩ := runSchedule_upToRandom (dt := dt) (dc := dc)
      (scheduleOK_append (scheduleOK_repeat hs k) ht) hl g₀
    refine ⟨g₂, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, Rules.runSchedule_append, h₀,
      h₂, h₁]
    change ((((rules.runSchedule t l).shift (k * dt) (k * dc)).shift dt dc).withRandom g₂) = _
    rw [Level.shift_shift, Nat.succ_mul, Nat.succ_mul]

end Driven

/-! ### Deciding that a level is calm -/

/-- Every value of the trie satisfies `P`. -/
def trieAll {α : Type} (P : α → Bool) : Trie α → Bool
  | .leaf => true
  | .node l v r => trieAll P l && v.all P && trieAll P r

theorem trieAll_get {α : Type} {P : α → Bool} :
    ∀ {t : Trie α}, trieAll P t = true → ∀ {k : ℕ} {v : α}, t.get k = some v → P v = true
  | .leaf, _, _, _, h => nomatch h
  | .node l w r, ht, k, v, h => by
    simp only [trieAll, Bool.and_eq_true] at ht
    obtain ⟨⟨hl, hw⟩, hr⟩ := ht
    cases k with
    | zero =>
      have e : w = some v := h
      rw [e] at hw
      exact hw
    | succ k =>
      have e : (if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)) = some v := h
      split at e
      · exact trieAll_get hl e
      · exact trieAll_get hr e

/-- The decidable form of `Calm`, for a level between two game ticks: every block and every
block entity is allowed, and the level has no entity, no scheduled fluid tick, no random ticks,
no drops and no pending neighbour update. -/
def calm (l : Level) : Bool :=
  trieAll allowed l.world.cells.tree && l.entities.isEmpty &&
    trieAll beOK l.blockEntities.tree && l.fluidTicks.isEmpty && l.fluidTicksToRun.isEmpty &&
    decide (l.randomTickSpeed = 0 ∧ l.blockDrops = false) && l.updateStack.isEmpty &&
    l.updatesAdded.isEmpty

theorem Calm.of_calm {l : Level} (h : calm l = true) : Calm l := by
  simp only [calm, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨fun p => ?_, h2, fun p be hp => trieAll_get h3 hp, h4, h5, h6, ?_, ?_⟩
  · change allowed ((l.world.cells.tree.get p.key).getD .AIR) = true
    cases e : l.world.cells.tree.get p.key with
    | none => rfl
    | some v => exact trieAll_get h1 e
  · rw [h7]
    exact updOK_nil
  · rw [h8]
    exact updOK_nil

end ShiftInvariant

assert_standard_axioms ShiftInvariant.step_shiftR
assert_standard_axioms ShiftInvariant.step_shift
assert_standard_axioms ShiftInvariant.step_upToRandom
assert_standard_axioms ShiftInvariant.steps_cycle
assert_standard_axioms ShiftInvariant.steps_cycle_mod
assert_standard_axioms ShiftInvariant.blockAt_steps_cycle
assert_standard_axioms ShiftInvariant.blocksAt_steps_cycle
assert_standard_axioms ShiftInvariant.dustPower_steps_cycle
assert_standard_axioms ShiftInvariant.blockEntities_steps_cycle
assert_standard_axioms ShiftInvariant.overflow_steps_cycle
assert_standard_axioms ShiftInvariant.calm_step
assert_standard_axioms ShiftInvariant.calm_steps
assert_standard_axioms ShiftInvariant.shiftStamped_eq_shift
assert_standard_axioms ShiftInvariant.steps_cycleUpToRandom
assert_standard_axioms ShiftInvariant.steps_cycleUpToRandom_mod
assert_standard_axioms ShiftInvariant.blockAt_steps_cycleUpToRandom
assert_standard_axioms ShiftInvariant.blocksAt_steps_cycleUpToRandom
assert_standard_axioms ShiftInvariant.overflow_steps_cycleUpToRandom
assert_standard_axioms ShiftInvariant.steps_cycle_take
assert_standard_axioms ShiftInvariant.steps_cycleUpToRandom_take
assert_standard_axioms ShiftInvariant.commutes_input
assert_standard_axioms ShiftInvariant.commutes_runSchedule
assert_standard_axioms ShiftInvariant.runSchedule_shift
assert_standard_axioms ShiftInvariant.runSchedule_upToRandom
assert_standard_axioms ShiftInvariant.runSchedule_cycle
assert_standard_axioms ShiftInvariant.runSchedule_cycleUpToRandom
assert_standard_axioms ShiftInvariant.Calm.of_calm

end Redstone
