import RedstoneProps.ShiftInvariance.Basic
import RedstoneProps.ShiftInvariance.Torch
import RedstoneProps.ShiftInvariance.Diode
import RedstoneProps.ShiftInvariance.Dust
import RedstoneProps.ShiftInvariance.Simple
import RedstoneProps.ShiftInvariance.Piston
import RedstoneProps.ShiftInvariance.Rules

/-!
# A game tick commutes with the time shift

A clock never rests, so what `formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever` can
check about it is a *cycle certificate* (`Rules.Cycle`): after one period the level is itself, moved
on in time (`Level.shift`). That the clock then repeats for ever needs one more fact
(`Rules.periodic_of_shiftInvariant`): a game tick does the same thing to a level and to the level
moved on in time. This file proves that fact for a class of levels, and with it that the clocks of
that class run for ever.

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

The files `Forever*.lean` of the clock entries of `formal/RedstoneProps`, `Observer`, `PistonBasic`
and `Memory`, and `Clock/RepeaterRing.lean` and `Clock/TorchRepeater.lean`, use these.

## How it is proved

`formal/RedstoneProps/RedstoneProps/ShiftInvariance/Basic.lean` has the framework and everything a
game tick does that is not the reaction of one block; `Torch.lean`, `Diode.lean` (repeater and
comparator), `Dust.lean`, `Simple.lean` (lamp, copper bulb, lever, button, observer, note block) and
`Piston.lean` have the reactions of the components, a `BehOK` for each;
`formal/RedstoneProps/RedstoneProps/ShiftInvariance/Rules.lean` puts them together:

* every allowed block has a behaviour whose reactions commute with the shift (`behOK_rules`);
* the environment of the rules is good at every nesting depth (`envOK_rules`), by induction
  on the depth;
* so a game tick commutes with the shift (`step_shiftR`), and so does an input
  (`commutesK_input`).

All of this is stated for *kinds* `K` (`ShiftInvariant.Kinds`): where the containers of the
level are, and whether it may have pistons. The class of this file is the case without
containers (`Calm l` is `Joint Kinds.none l`), and what is stated here for `Level.shift` is
what `Rules.lean` proves for the shift that also moves the time stamps of the hoppers, on a
level that has none (`shiftStamped_eq_shift`). The case with containers is
`formal/RedstoneProps/RedstoneProps/ShiftInvarianceHoppersBesideRedstone.lean`.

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
  `Level.shiftStamped`, which moves the stamps too. The commutation with it is proved for
  levels of hoppers, chests, barrels, droppers and dispensers among blocks that do nothing
  (`ShiftInvariant.Depot`, in `formal/RedstoneProps/RedstoneProps/ShiftInvarianceWithHoppers.lean`),
  and for levels in which **hoppers, chests and barrels stand next to the blocks of this class that
  react**, pistons excepted (`ShiftInvariant.Joint`, in
  `formal/RedstoneProps/RedstoneProps/ShiftInvarianceHoppersBesideRedstone.lean`): a comparator that
  measures a hopper, an item sorter, a hopper that a torch locks.
* **Pistons next to containers**, and with them `ContainerSignal/HopperClock.lean` (hoppers,
  comparators, pistons), which keeps its certificates of one period. A piston writes blocks
  to positions that the structure resolver computes, and that these are never the positions
  of containers is not proved (the top of `Joint.lean`).
* **Droppers and dispensers that fire.** Not proved. A dropper or dispenser with more than
  one filled slot chooses the slot by a random number
  (`DispenserBlockEntity.getRandomSlot`): what it does depends on the state of the
  generator, so for it only the exact statement can hold, while every firing advances the
  generator, so that a circuit with it has a certificate only up to the generator.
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

/-- The levels of the class without containers (`Kinds.none`): every block is allowed, pistons
included, every block entity is that of a comparator or of a block a piston is moving, and
the level has no entity, no scheduled fluid tick, no random ticks, and the game rule
`block_drops` off. -/
abbrev Calm (l : Level) : Prop := Joint Kinds.none l

/-! ### The theorem -/

section Main

variable {dt dc : ℕ}

attribute [local irreducible] Level.tick Rules.env maxDepth

/-- A calm level has no hopper, so the shift that also moves the time stamps of the hoppers
is the plain shift. -/
theorem shiftStamped_eq_shift {l : Level} (hl : Calm l) (dt dc : ℕ) :
    l.shiftStamped dt dc = l.shift dt dc := by
  have hm : l.blockEntities.map (BlockEntity.shiftStamp dt) = l.blockEntities := by
    refine PosMap.ext fun q => ?_
    rw [PosMap.map_apply]
    cases hq : l.blockEntities q with
    | none => rfl
    | some be =>
      have hbe : (l.blockEntities q).all (beOK Kinds.none) = true := (hl.bes q).1 rfl
      rw [hq] at hbe
      exact congrArg some (shiftStamp_of_beOK hbe dt)
  unfold Level.shiftStamped
  rw [hm]
  rfl

/-- On a calm level the level that the lemmas compare with is the plain shift, with the given
state of the random number generator. -/
theorem shiftR_eq_shift {l : Level} (hl : Calm l) (g : JavaRandom) :
    l.shiftR dt dc g = (l.shift dt dc).withRandom g := by
  unfold Level.shiftR
  rw [shiftStamped_eq_shift hl]

/-- **A game tick commutes with the time shift on calm levels, and keeps them calm.** -/
theorem step_shift {l : Level} (hl : Calm l) :
    rules.step (l.shift dt dc) = (rules.step l).shift dt dc ∧ Calm (rules.step l) := by
  obtain ⟨⟨g', hg', h⟩, hc⟩ :=
    step_shiftR (m := false) (dt := dt) (dc := dc) hl l.random fun _ => rfl
  rw [hg' rfl, shiftR_eq_shift hl, shiftR_eq_shift hc] at h
  exact ⟨h, hc⟩

/-- **A game tick commutes with the time shift on calm levels up to the state of the random
number generator, whatever that state is.** -/
theorem step_upToRandom {l : Level} (hl : Calm l) (g : JavaRandom) :
    ∃ g', rules.step ((l.shift dt dc).withRandom g) =
      ((rules.step l).shift dt dc).withRandom g' := by
  obtain ⟨⟨g', -, h⟩, hc⟩ :=
    step_shiftR (m := true) (dt := dt) (dc := dc) hl g fun h => nomatch h
  rw [shiftR_eq_shift hl, shiftR_eq_shift hc] at h
  exact ⟨g', h⟩

/-- A game tick of a calm level gives a calm level. -/
theorem calm_step {l : Level} (hl : Calm l) : Calm (rules.step l) := joint_step hl

/-- Any number of game ticks of a calm level gives a calm level. -/
theorem calm_steps {l : Level} (hl : Calm l) (n : ℕ) : Calm (rules.steps n l) := joint_steps hl n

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

/-- `f` commutes with the shift on calm levels and keeps them calm, in the mode `m`. -/
abbrev Commutes (m : Bool) (dt dc : ℕ) (f : Level → Level) : Prop :=
  CommutesK Kinds.none m dt dc f

variable {m : Bool} {dt dc : ℕ}

theorem commutes_step : Commutes m dt dc rules.step := commutesK_step

theorem commutes_input {i : Input} (hi : inputOK Kinds.none i = true) :
    Commutes m dt dc (rules.input i) := commutesK_input hi

/-- Every input of the schedule is one the lemmas cover. -/
def scheduleOK (s : Schedule) : Bool := scheduleOKK Kinds.none s

theorem scheduleOK_append {s t : Schedule} (hs : scheduleOK s = true) (ht : scheduleOK t = true) :
    scheduleOK (s ++ t) = true := scheduleOKK_append hs ht

theorem scheduleOK_repeat {s : Schedule} (hs : scheduleOK s = true) (k : ℕ) :
    scheduleOK (List.replicate k s).flatten = true := scheduleOKK_repeat hs k

theorem scheduleOK_take {s : Schedule} (hs : scheduleOK s = true) (j : ℕ) :
    scheduleOK (s.take j) = true := scheduleOKK_take hs j

/-- **A run with inputs commutes with the time shift on calm levels**, in either mode. -/
theorem commutes_runSchedule {s : Schedule} (hs : scheduleOK s = true) :
    Commutes m dt dc (rules.runSchedule s) := commutesK_runSchedule hs

end Inputs

section Driven

variable {dt dc : ℕ}

/-- **A run with inputs commutes with the time shift on calm levels, and keeps them calm.** -/
theorem runSchedule_shift {s : Schedule} (hs : scheduleOK s = true) {l : Level} (hl : Calm l) :
    rules.runSchedule s (l.shift dt dc) = (rules.runSchedule s l).shift dt dc ∧
      Calm (rules.runSchedule s l) := by
  obtain ⟨⟨g', hg', h⟩, hc⟩ :=
    commutes_runSchedule (m := false) (dt := dt) (dc := dc) hs l l.random hl fun _ => rfl
  rw [hg' rfl, shiftR_eq_shift hl, shiftR_eq_shift hc] at h
  exact ⟨h, hc⟩

/-- The same up to the state of the random number generator, whatever that state is. -/
theorem runSchedule_upToRandom {s : Schedule} (hs : scheduleOK s = true) {l : Level}
    (hl : Calm l) (g : JavaRandom) :
    ∃ g', rules.runSchedule s ((l.shift dt dc).withRandom g) =
      ((rules.runSchedule s l).shift dt dc).withRandom g' := by
  obtain ⟨⟨g', -, h⟩, hc⟩ :=
    commutes_runSchedule (m := true) (dt := dt) (dc := dc) hs l g hl fun h => nomatch h
  rw [shiftR_eq_shift hl, shiftR_eq_shift hc] at h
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

/-- The decidable form of `Calm`, for a level between two game ticks: every block and every
block entity is allowed, and the level has no entity, no scheduled fluid tick, no random ticks,
no drops and no pending neighbour update. -/
def calm (l : Level) : Bool :=
  trieAll (allowed Kinds.none) l.world.cells.tree && l.entities.isEmpty &&
    trieAll (beOK Kinds.none) l.blockEntities.tree && l.fluidTicks.isEmpty &&
    l.fluidTicksToRun.isEmpty &&
    decide (l.randomTickSpeed = 0 ∧ l.blockDrops = false) && l.updateStack.isEmpty &&
    l.updatesAdded.isEmpty

theorem Calm.of_calm {l : Level} (h : calm l = true) : Calm l := by
  simp only [calm, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨fun p => ?_, h2, fun p => ⟨fun _ => ?_, fun k hk => by cases hk⟩, h4, h5, h6, ?_, ?_⟩
  · haveI : At Kinds.none none p := ⟨rfl⟩
    refine Is.of_allowed ?_
    change allowed Kinds.none ((l.world.cells.tree.get p.key).getD .AIR) = true
    cases e : l.world.cells.tree.get p.key with
    | none => rfl
    | some v => exact trieAll_get h1 e
  · cases e : l.blockEntities p with
    | none => rfl
    | some be => exact trieAll_get h3 e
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
