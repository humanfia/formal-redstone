import Redstone.Proof.Build
import Redstone.Proof.Checkpoint

/-!
# Levels at rest, and levels that repeat

Kernel evaluation proves what a circuit does for a given number of game ticks. Two general
facts turn that into statements about all later times.

**Rest.** A level is *quiescent* (`Level.Quiescent`, decidable) when nothing in it is waiting to
happen: no scheduled tick, no block event, no entity, no ticking block entity, no neighbour
update, no random ticks. A game tick of a quiescent level changes the clocks and nothing else,
under any rules (`Rules.step_of_quiescent`), so it stays as it is for ever
(`Rules.steps_of_quiescent`, `Rules.blockAt_steps_of_quiescent`). A theorem such as "the lamp
stays lit" is: the run ends in a checkpoint, the checkpoint is quiescent (by evaluation), and
its lamp is lit.

This is the general theorem only for levels without ticking block entities. A level with a
hopper is never quiescent in this sense, because the hopper is ticked every game tick and
records the game time; `Redstone/Proof/QuiescentBE.lean` has the notion of rest for levels
whose hoppers have nothing to do.

**Repetition.** A clock never rests. What can be checked is a *cycle certificate*: after one
period the level is the level it was, moved on in time. There are three, each weaker than the
one before it, and each is one comparison of two checkpoints:

* `Rules.Cycle`: after one period the level is itself with the game time, the due times of
  the scheduled ticks and the times of the recent torch toggles moved on by the period, and
  the counter that orders scheduled ticks by a constant (`Level.shift`). For clocks of
  repeaters, torches, dust, comparators, observers.
* `Rules.CycleStamped`: the same, and the time stamps inside the block entities moved on by
  the period too (`Level.shiftStamped`). For clocks with hoppers.
* `Rules.CycleUpToRandom`: the same as `CycleStamped`, with *some* state of the random number
  generator. For clocks with pistons, or anything else that draws a random number.

A hopper records the game time at which it was last ticked, so a level with a hopper is never
`Level.shift` of an earlier one: `Level.shiftStamped` moves that stamp too. Most other times
in a block entity are durations (a cooldown, a burn time) and repeat as they are. Two are
absolute game times that `shiftStamped` does **not** move: the time a command block last ran
(`BlockEntities.CommandBlock.lastExecution`) and the time a sculk sensor heard its best
candidate (`VibrationData.selector`). A clock with one of them has no certificate here. Every
stroke of a piston draws from the level's
random number generator, for the pitch of its sound, so a clock with a piston never comes
back to the same generator: `Rules.CycleUpToRandom` leaves that field out.

**What a certificate says and does not say.** It says that the level repeats *once*: the
blocks, the block entities, the scheduled ticks with their due times and their order, the
block events and every counter are what they were one period earlier, moved on in time
(`CycleUpToRandom.blockAt`, `.world`, `.blockEntities`, `.overflow`). It does not say that the
clock runs for ever. That needs the game tick to do the same thing to a level and to the level
moved on in time, on the levels of one period, which is false for rules in general (a
daylight detector reads the time of day) and is a fact about the blocks of the circuit:

* `Rules.periodic_of_shiftInvariant` is the conditional statement for `Rules.Cycle`. Its
  hypothesis is proved in `Redstone/Lemmas/ShiftInvariant.lean` for the levels of class
  `ShiftInvariant.Calm` (plain blocks, dust, repeaters, torches, comparators, observers, lamps,
  levers, buttons, pistons, copper bulbs, note blocks; the list is at the top of that file).
* `Rules.periodic_of_commute` is the same for any map of levels (with `Level.shiftStamped` it
  is the statement for `CycleStamped`), and `Rules.periodic_upToRandom` for `CycleUpToRandom`.
  The hypothesis of the last one is stronger: the game tick must also do the same thing
  *whatever the state of the random number generator*, up to that state. It holds when the
  random numbers are drawn for sounds only; it is false for a dropper, whose choice of slot is
  a random number. It is proved for class `Calm`, pistons included. For hoppers the
  hypothesis of `Rules.periodic_of_commute` with `Level.shiftStamped` is proved for the levels
  of class `ShiftInvariant.Depot` (`Redstone/Lemmas/ShiftInvariant/Hopper.lean`): hoppers,
  chests, barrels, droppers and dispensers as containers among blocks that do not react,
  and for the levels of class `ShiftInvariant.Joint`
  (`Redstone/Lemmas/ShiftInvariant/Joint.lean`): hoppers, chests and barrels next to redstone
  components that react, pistons excepted.

A level that moves (a flying machine) has the same certificate with the blocks translated:
`Redstone/Proof/Translate.lean`.

Left out: a general proof that a game tick commutes with any of these shifts.
-/

namespace Redstone

namespace Level

/-- Nothing in the level is waiting to happen. See `Quiescent`. -/
def quiescent (l : Level) : Bool :=
  decide (l.ticks = []) && decide (l.ticksToRun = []) && decide (l.fluidTicks = []) &&
  decide (l.fluidTicksToRun = []) && decide (l.blockEvents = []) && l.entities.isEmpty &&
  decide (l.blockEntityTickers = []) && decide (l.pendingBlockEntityTickers = []) &&
  decide (l.tickedBlockEntities = []) && decide (l.handlingTick = false) &&
  decide (l.tickingBlockEntities = false) && decide (l.randomTickSpeed = 0) &&
  decide (l.updateStack = []) && decide (l.lightWorld = l.world)

/-- The level is at rest between two game ticks: no scheduled block or fluid tick, no block
event, no entity, no ticking block entity, no pending neighbour update, no random ticks, and
the light engine has seen the blocks as they are. -/
def Quiescent (l : Level) : Prop := l.quiescent = true

instance (l : Level) : Decidable l.Quiescent := inferInstanceAs (Decidable (_ = true))

/-- The level with the game time moved on by `n` game ticks, and the overworld clock too if
the game rule `advance_time` is set. -/
def advance (l : Level) (n : ℕ) : Level :=
  { l with
    gameTime := l.gameTime + n
    dayTime := if l.advanceTime then l.dayTime + n else l.dayTime }

@[simp]
theorem advance_zero (l : Level) : l.advance 0 = l := by
  cases l
  simp [advance]

theorem advance_advance (l : Level) (m n : ℕ) : (l.advance m).advance n = l.advance (m + n) := by
  cases l
  simp only [advance, mk.injEq, true_and, Nat.add_assoc]
  split <;> simp [Nat.add_assoc]

@[simp]
theorem blockAt_advance (l : Level) (n : ℕ) : (l.advance n).blockAt = l.blockAt := rfl

@[simp]
theorem blocksAt_advance (l : Level) (n : ℕ) : (l.advance n).blocksAt = l.blocksAt := rfl

@[simp]
theorem dustPower_advance (l : Level) (n : ℕ) : (l.advance n).dustPower = l.dustPower := rfl

@[simp]
theorem itemCount_advance (l : Level) (n : ℕ) : (l.advance n).itemCount = l.itemCount := rfl

@[simp]
theorem world_advance (l : Level) (n : ℕ) : (l.advance n).world = l.world := rfl

@[simp]
theorem blockEntities_advance (l : Level) (n : ℕ) :
    (l.advance n).blockEntities = l.blockEntities := rfl

@[simp]
theorem overflow_advance (l : Level) (n : ℕ) : (l.advance n).overflow = l.overflow := rfl

@[simp]
theorem gameTime_advance (l : Level) (n : ℕ) : (l.advance n).gameTime = l.gameTime + n := rfl

/-- A quiescent level stays quiescent while only its clocks move. -/
theorem Quiescent.advance {l : Level} (h : l.Quiescent) (n : ℕ) : (l.advance n).Quiescent := h

end Level

namespace Rules

variable (r : Rules)

/-- **A game tick of a quiescent level changes the clocks and nothing else**, whatever the
rules: the game time goes up by one, the overworld clock too if `advance_time` is set, and
every other field of the level is what it was. -/
theorem step_of_quiescent {l : Level} (h : l.Quiescent) : r.step l = l.advance 1 := by
  obtain ⟨world, blockEntities, blockEntityTickers, pendingBlockEntityTickers,
    tickingBlockEntities, handlingTick, tickedBlockEntities, ticks, ticksToRun, subTickCount,
    blockEvents, entities, nextEntityIndex, gameTime, random, lootSequences, updateStack,
    updatesAdded, updateCount, overflow, recentTorchToggles, dayTime, advanceTime, weather,
    lightWorld, playerMenu, fluidTicks, fluidTicksToRun, randValue, randomTickSpeed, blockDrops,
    randomTickBox, randomSourceCount, fireSpreadRadiusAroundPlayer, blockEntityTickerStates⟩ := l
  simp only [Level.Quiescent, Level.quiescent, Bool.and_eq_true, decide_eq_true_eq,
    List.isEmpty_iff, and_assoc] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- A quiescent level is quiescent after a game tick. -/
theorem quiescent_step {l : Level} (h : l.Quiescent) : (r.step l).Quiescent := by
  rw [step_of_quiescent r h]
  exact h.advance 1

/-- **A quiescent level stays as it is for ever**: after any number of game ticks only its
clocks have moved. -/
theorem steps_of_quiescent {l : Level} (h : l.Quiescent) (n : ℕ) : r.steps n l = l.advance n := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    rw [steps_add, ih, steps, Function.iterate_one, step_of_quiescent r (h.advance n),
      Level.advance_advance]

/-- Any number of game ticks without input leaves a quiescent level as it is, up to its
clocks. -/
theorem runSchedule_idle_of_quiescent {l : Level} (h : l.Quiescent) (n : ℕ) :
    r.runSchedule (.idle n) l = l.advance n := by
  rw [runSchedule_idle, steps_of_quiescent r h]

/-- The blocks of a quiescent level never change. -/
theorem blockAt_steps_of_quiescent {l : Level} (h : l.Quiescent) (n : ℕ) (p : Pos) :
    (r.steps n l).blockAt p = l.blockAt p := by
  rw [steps_of_quiescent r h, Level.blockAt_advance]

/-- The block entities of a quiescent level never change. -/
theorem blockEntities_steps_of_quiescent {l : Level} (h : l.Quiescent) (n : ℕ) :
    (r.steps n l).blockEntities = l.blockEntities := by
  rw [steps_of_quiescent r h, Level.blockEntities_advance]

/-- A quiescent level never reaches a bound of the model. -/
theorem overflow_steps_of_quiescent {l : Level} (h : l.Quiescent) (n : ℕ) :
    (r.steps n l).overflow = l.overflow := by
  rw [steps_of_quiescent r h, Level.overflow_advance]

end Rules

/-! ### Cycles -/

namespace ScheduledTickOf

/-- The tick due `dt` game ticks later, scheduled `dc` scheduled ticks later. -/
def shift {α : Type} (dt dc : ℕ) (t : ScheduledTickOf α) : ScheduledTickOf α :=
  { t with trigger := t.trigger + dt, order := t.order + dc }

theorem shift_shift {α : Type} (dt dc dt' dc' : ℕ) (t : ScheduledTickOf α) :
    (t.shift dt dc).shift dt' dc' = t.shift (dt + dt') (dc + dc') := by
  simp [shift, Nat.add_assoc]

end ScheduledTickOf

namespace Level

/-- The same level `dt` game ticks later, after `dc` more ticks have been scheduled: the game
time, the overworld clock (if `advance_time` is set), the due times of the scheduled block and
fluid ticks and the times of the recent torch toggles are moved on by `dt`; the counter that
orders scheduled ticks, and the order of every scheduled tick, by `dc`. Blocks, block entities
and everything else are the same. -/
def shift (l : Level) (dt dc : ℕ) : Level :=
  { l with
    gameTime := l.gameTime + dt
    dayTime := if l.advanceTime then l.dayTime + dt else l.dayTime
    ticks := l.ticks.map (·.shift dt dc)
    ticksToRun := l.ticksToRun.map (·.shift dt dc)
    fluidTicks := l.fluidTicks.map (·.shift dt dc)
    fluidTicksToRun := l.fluidTicksToRun.map (·.shift dt dc)
    subTickCount := l.subTickCount + dc
    recentTorchToggles := l.recentTorchToggles.map fun e => (e.1, e.2 + dt) }

theorem shift_shift (l : Level) (dt dc dt' dc' : ℕ) :
    (l.shift dt dc).shift dt' dc' = l.shift (dt + dt') (dc + dc') := by
  obtain ⟨world, blockEntities, blockEntityTickers, pendingBlockEntityTickers,
    tickingBlockEntities, handlingTick, tickedBlockEntities, ticks, ticksToRun, subTickCount,
    blockEvents, entities, nextEntityIndex, gameTime, random, lootSequences, updateStack,
    updatesAdded, updateCount, overflow, recentTorchToggles, dayTime, advanceTime, weather,
    lightWorld, playerMenu, fluidTicks, fluidTicksToRun, randValue, randomTickSpeed, blockDrops,
    randomTickBox, randomSourceCount, fireSpreadRadiusAroundPlayer, blockEntityTickerStates⟩ := l
  cases advanceTime <;>
    simp [shift, ScheduledTickOf.shift, Function.comp_def, Nat.add_assoc]

@[simp]
theorem blockAt_shift (l : Level) (dt dc : ℕ) : (l.shift dt dc).blockAt = l.blockAt := rfl

@[simp]
theorem world_shift (l : Level) (dt dc : ℕ) : (l.shift dt dc).world = l.world := rfl

@[simp]
theorem blockEntities_shift (l : Level) (dt dc : ℕ) :
    (l.shift dt dc).blockEntities = l.blockEntities := rfl

@[simp]
theorem overflow_shift (l : Level) (dt dc : ℕ) : (l.shift dt dc).overflow = l.overflow := rfl

end Level

namespace Rules

variable (r : Rules)

/-- A **cycle certificate**: `period` game ticks take the level `l` to itself, shifted in time
by the period, with `dc` more ticks scheduled. For checkpoints this is one comparison:
`Level.eq_of_beqBlocks (by circuit_decide)` on the two literals.

It says that the level repeats once. That it repeats for ever is
`periodic_of_shiftInvariant`, under a hypothesis that `Redstone/Lemmas/ShiftInvariant.lean`
proves for levels of air, stone, blocks of redstone, repeaters and redstone torches. -/
def Cycle (l : Level) (period dc : ℕ) : Prop := r.steps period l = l.shift period dc

/-- If a game tick commutes with the time shift on the first `m` levels of the run from `l`,
then so do `i` game ticks, for `i` up to `m`. -/
theorem steps_shift_of_shiftInvariant {l : Level} {m dt dc : ℕ}
    (hinv : ∀ i < m, r.step ((r.steps i l).shift dt dc) = (r.step (r.steps i l)).shift dt dc)
    (i : ℕ) (hi : i ≤ m) : r.steps i (l.shift dt dc) = (r.steps i l).shift dt dc := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [steps_add, ih (Nat.le_of_succ_le hi), steps, Function.iterate_one, hinv i hi, steps_add]
    rfl

/-- From a cycle certificate to periodicity for ever, **if** a game tick commutes with the
time shift on the levels of one period of the cycle. Under that hypothesis the level after `k`
periods is the level shifted `k` times. -/
theorem periodic_of_shiftInvariant {l : Level} {period dc : ℕ} (hc : r.Cycle l period dc)
    (hinv : ∀ i < period, ∀ k, r.step ((r.steps i l).shift (k * period) (k * dc)) =
      (r.step (r.steps i l)).shift (k * period) (k * dc)) (k : ℕ) :
    r.steps (k * period) l = l.shift (k * period) (k * dc) := by
  induction k with
  | zero =>
    cases l
    simp [steps, Level.shift, ScheduledTickOf.shift]
  | succ k ih =>
    rw [Nat.succ_mul, steps_add, ih,
      steps_shift_of_shiftInvariant r (fun i hi => hinv i hi k) period (Nat.le_refl _), hc,
      Level.shift_shift, Nat.succ_mul, Nat.add_comm period, Nat.add_comm dc]

/-- Under the hypothesis of `periodic_of_shiftInvariant` the blocks repeat for ever: the block
at a position `i` game ticks into any later period is the block `i` game ticks into the
first. -/
theorem blockAt_periodic {l : Level} {period dc : ℕ} (hc : r.Cycle l period dc)
    (hinv : ∀ i < period, ∀ k, r.step ((r.steps i l).shift (k * period) (k * dc)) =
      (r.step (r.steps i l)).shift (k * period) (k * dc)) (k i : ℕ) (hi : i ≤ period)
    (p : Pos) : (r.steps (k * period + i) l).blockAt p = (r.steps i l).blockAt p := by
  rw [steps_add, periodic_of_shiftInvariant r hc hinv,
    steps_shift_of_shiftInvariant r (fun i hi => hinv i hi k) i hi, Level.blockAt_shift]

end Rules

/-! ### Cycles of levels with time stamps in block entities, and up to the random generator -/

namespace BlockEntity

/-- The block entity `dt` game ticks later: the game time a hopper was last ticked at
(`tickedGameTime`) is moved on. Not moved: the game time a command block last ran, and the
game time a sculk sensor heard its candidate vibration. -/
def shiftStamp (dt : ℕ) : BlockEntity → BlockEntity
  | .hopper h => .hopper { h with tickedGameTime := h.tickedGameTime + dt }
  | be => be

@[simp]
theorem shiftStamp_zero (be : BlockEntity) : shiftStamp 0 be = be := by
  cases be <;> rfl

theorem shiftStamp_shiftStamp (dt dt' : ℕ) (be : BlockEntity) :
    shiftStamp dt' (shiftStamp dt be) = shiftStamp (dt + dt') be := by
  cases be with
  | hopper h => simp [shiftStamp, Nat.add_assoc]
  | _ => rfl

end BlockEntity

namespace Level

/-- The level with another state of the random number generator. -/
def withRandom (l : Level) (random : JavaRandom) : Level := { l with random := random }

@[simp]
theorem withRandom_random (l : Level) : l.withRandom l.random = l := rfl

@[simp]
theorem withRandom_withRandom (l : Level) (g g' : JavaRandom) :
    (l.withRandom g).withRandom g' = l.withRandom g' := rfl

@[simp]
theorem blockAt_withRandom (l : Level) (g : JavaRandom) : (l.withRandom g).blockAt = l.blockAt :=
  rfl

@[simp]
theorem world_withRandom (l : Level) (g : JavaRandom) : (l.withRandom g).world = l.world := rfl

@[simp]
theorem blockEntities_withRandom (l : Level) (g : JavaRandom) :
    (l.withRandom g).blockEntities = l.blockEntities := rfl

@[simp]
theorem overflow_withRandom (l : Level) (g : JavaRandom) :
    (l.withRandom g).overflow = l.overflow := rfl

/-- `Level.shift`, and the time stamps inside the block entities moved on by `dt` as well
(`BlockEntity.shiftStamp`): the same level `dt` game ticks later, after `dc` more ticks have
been scheduled, for a level with hoppers. Without a hopper it is `Level.shift`
(`shiftStamped_eq_shift`). -/
def shiftStamped (l : Level) (dt dc : ℕ) : Level :=
  { l.shift dt dc with blockEntities := l.blockEntities.map (BlockEntity.shiftStamp dt) }

theorem map_shiftStamp_zero (m : PosMap BlockEntity) : m.map (BlockEntity.shiftStamp 0) = m := by
  ext q
  rw [PosMap.map_apply]
  cases m q <;> simp

theorem map_shiftStamp_shiftStamp (dt dt' : ℕ) (m : PosMap BlockEntity) :
    (m.map (BlockEntity.shiftStamp dt)).map (BlockEntity.shiftStamp dt') =
      m.map (BlockEntity.shiftStamp (dt + dt')) := by
  ext q
  rw [PosMap.map_apply, PosMap.map_apply, PosMap.map_apply]
  cases m q <;> simp [BlockEntity.shiftStamp_shiftStamp]

@[simp]
theorem shift_zero (l : Level) : l.shift 0 0 = l := by
  cases l
  simp [shift, ScheduledTickOf.shift]

@[simp]
theorem shiftStamped_zero (l : Level) : l.shiftStamped 0 0 = l := by
  cases l
  simp [shiftStamped, shift, ScheduledTickOf.shift, map_shiftStamp_zero]

theorem shiftStamped_shiftStamped (l : Level) (dt dc dt' dc' : ℕ) :
    (l.shiftStamped dt dc).shiftStamped dt' dc' = l.shiftStamped (dt + dt') (dc + dc') := by
  obtain ⟨world, blockEntities, blockEntityTickers, pendingBlockEntityTickers,
    tickingBlockEntities, handlingTick, tickedBlockEntities, ticks, ticksToRun, subTickCount,
    blockEvents, entities, nextEntityIndex, gameTime, random, lootSequences, updateStack,
    updatesAdded, updateCount, overflow, recentTorchToggles, dayTime, advanceTime, weather,
    lightWorld, playerMenu, fluidTicks, fluidTicksToRun, randValue, randomTickSpeed, blockDrops,
    randomTickBox, randomSourceCount, fireSpreadRadiusAroundPlayer, blockEntityTickerStates⟩ := l
  cases advanceTime <;>
    simp [shiftStamped, shift, ScheduledTickOf.shift, Function.comp_def, Nat.add_assoc,
      map_shiftStamp_shiftStamp]

theorem shiftStamped_withRandom (l : Level) (g : JavaRandom) (dt dc : ℕ) :
    (l.withRandom g).shiftStamped dt dc = (l.shiftStamped dt dc).withRandom g := rfl

@[simp]
theorem blockAt_shiftStamped (l : Level) (dt dc : ℕ) : (l.shiftStamped dt dc).blockAt = l.blockAt :=
  rfl

@[simp]
theorem world_shiftStamped (l : Level) (dt dc : ℕ) : (l.shiftStamped dt dc).world = l.world := rfl

@[simp]
theorem overflow_shiftStamped (l : Level) (dt dc : ℕ) :
    (l.shiftStamped dt dc).overflow = l.overflow := rfl

@[simp]
theorem gameTime_shiftStamped (l : Level) (dt dc : ℕ) :
    (l.shiftStamped dt dc).gameTime = l.gameTime + dt := rfl

@[simp]
theorem blockEntities_shiftStamped (l : Level) (dt dc : ℕ) (p : Pos) :
    (l.shiftStamped dt dc).blockEntities p =
      (l.blockEntities p).map (BlockEntity.shiftStamp dt) :=
  PosMap.map_apply _ _ _

/-- The number of items in a hopper does not change with its time stamp. -/
@[simp]
theorem itemCount_shiftStamped (l : Level) (dt dc : ℕ) (p : Pos) :
    (l.shiftStamped dt dc).itemCount p = l.itemCount p := by
  unfold itemCount
  rw [blockEntities_shiftStamped]
  cases l.blockEntities p with
  | none => rfl
  | some be => cases be <;> rfl

/-- No block entity of the level is a hopper: the level has no time stamp to move. -/
def noStamps (l : Level) : Bool :=
  l.blockEntities.toList.all fun e =>
    match e.2 with
    | .hopper _ => false
    | _ => true

/-- Without a hopper the two shifts are the same. -/
theorem shiftStamped_eq_shift {l : Level} (h : l.noStamps = true) (dt dc : ℕ) :
    l.shiftStamped dt dc = l.shift dt dc := by
  have hm : l.blockEntities.map (BlockEntity.shiftStamp dt) = l.blockEntities := by
    ext q
    rw [PosMap.map_apply]
    cases hq : l.blockEntities q with
    | none => rfl
    | some be =>
      have hbe := List.all_eq_true.1 h (q, be) ((PosMap.mem_toList_iff _ _ _).2 hq)
      cases be with
      | hopper d => exact absurd hbe (by simp)
      | _ => rfl
  unfold shiftStamped
  rw [hm]
  rfl

end Level

namespace Rules

variable (r : Rules)

theorem steps_succ (n : ℕ) (l : Level) : r.steps (n + 1) l = r.step (r.steps n l) := by
  rw [steps_add, steps, Function.iterate_one]

/-- A relation between two levels that a game tick keeps, along the first `m` levels of the run
from the first of them, holds between the two runs: after `i` game ticks, for `i` up to `m`.
This is how a statement about one period is carried to a later period. -/
theorem steps_rel (R : Level → Level → Prop) {l l' : Level} {m : ℕ} (h : R l l')
    (hstep : ∀ i < m, ∀ a, R (r.steps i l) a → R (r.step (r.steps i l)) (r.step a))
    (i : ℕ) (hi : i ≤ m) : R (r.steps i l) (r.steps i l') := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [steps_succ, steps_succ]
    exact hstep i hi _ (ih (Nat.le_of_succ_le hi))

/-- If a game tick commutes with a map `σ` of levels on the first `m` levels of the run from
`l`, then so do `i` game ticks, for `i` up to `m`. -/
theorem steps_commute (σ : Level → Level) {l : Level} {m : ℕ}
    (hinv : ∀ i < m, r.step (σ (r.steps i l)) = σ (r.step (r.steps i l))) (i : ℕ) (hi : i ≤ m) :
    r.steps i (σ l) = σ (r.steps i l) :=
  r.steps_rel (fun a b => b = σ a) rfl (fun i hi a ha => by rw [ha, hinv i hi]) i hi

/-- From a cycle certificate to periodicity for ever, for any map `σ` of levels: **if** a game
tick commutes with every iterate of `σ` on the levels of one period, then the level after `k`
periods is the level with `σ` applied `k` times. With `σ := (·.shiftStamped period dc)` and a
`CycleStamped` this is the statement for a clock of hoppers. -/
theorem periodic_of_commute (σ : Level → Level) {l : Level} {period : ℕ}
    (hc : r.steps period l = σ l)
    (hinv : ∀ k, ∀ i < period, r.step (σ^[k] (r.steps i l)) = σ^[k] (r.step (r.steps i l)))
    (k : ℕ) : r.steps (k * period) l = σ^[k] l := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, steps, Function.iterate_zero, Function.iterate_zero]
  | succ k ih =>
    rw [Nat.succ_mul, steps_add, ih, steps_commute r (σ^[k]) (hinv k) period le_rfl, hc,
      ← Function.iterate_succ_apply]

/-- A **cycle certificate with time stamps**: `period` game ticks take the level `l` to itself,
shifted in time by the period, the time stamps of its hoppers included (`Level.shiftStamped`),
with `dc` more ticks scheduled. For checkpoints this is one comparison:
`Level.eq_of_beqBlocks (by circuit_decide)`.

It says that the level repeats once; `periodic_of_commute` is the conditional statement about
all later periods. -/
def CycleStamped (l : Level) (period dc : ℕ) : Prop :=
  r.steps period l = l.shiftStamped period dc

/-- A **cycle certificate up to the random number generator**: `period` game ticks take the
level `l` to itself, shifted in time by the period (`Level.shiftStamped`) with `dc` more ticks
scheduled, except for the state of the random number generator. Every other field is compared:
blocks, block entities, scheduled ticks with their due times and their order, block events,
counters.

It says that the level repeats once. It does *not* say that it repeats for ever, and it says
nothing about what the circuit would do had the generator been in another state:
`periodic_upToRandom` is the conditional statement, and its hypothesis asks for both. -/
def CycleUpToRandom (l : Level) (period dc : ℕ) : Prop :=
  ∃ random, r.steps period l = (l.shiftStamped period dc).withRandom random

variable {r}

/-- A certificate of the foundation is a certificate with time stamps, for a level without
hoppers. -/
theorem Cycle.stamped {l : Level} {period dc : ℕ} (h : r.Cycle l period dc)
    (hs : l.noStamps = true) : r.CycleStamped l period dc := by
  rw [CycleStamped, Level.shiftStamped_eq_shift hs]
  exact h

/-- An exact certificate is a certificate up to the random number generator. -/
theorem CycleStamped.upToRandom {l : Level} {period dc : ℕ} (h : r.CycleStamped l period dc) :
    r.CycleUpToRandom l period dc :=
  ⟨(l.shiftStamped period dc).random, h⟩

/-- After one period the blocks are where they were. -/
theorem CycleUpToRandom.blockAt {l : Level} {period dc : ℕ} (h : r.CycleUpToRandom l period dc)
    (p : Pos) : (r.steps period l).blockAt p = l.blockAt p := by
  obtain ⟨random, h⟩ := h
  rw [h]
  rfl

/-- After one period the blocks are the same. -/
theorem CycleUpToRandom.world {l : Level} {period dc : ℕ} (h : r.CycleUpToRandom l period dc) :
    (r.steps period l).world = l.world := by
  obtain ⟨random, h⟩ := h
  rw [h]
  rfl

/-- After one period the block entities are the same, but for the time stamps of the hoppers. -/
theorem CycleUpToRandom.blockEntities {l : Level} {period dc : ℕ}
    (h : r.CycleUpToRandom l period dc) (p : Pos) :
    (r.steps period l).blockEntities p =
      (l.blockEntities p).map (BlockEntity.shiftStamp period) := by
  obtain ⟨random, h⟩ := h
  rw [h]
  exact Level.blockEntities_shiftStamped l period dc p

/-- After one period the model has reached a bound only if it had before. -/
theorem CycleUpToRandom.overflow {l : Level} {period dc : ℕ}
    (h : r.CycleUpToRandom l period dc) : (r.steps period l).overflow = l.overflow := by
  obtain ⟨random, h⟩ := h
  rw [h]
  rfl

variable (r)

/-- From a certificate up to the random number generator to all later periods, for any map `τ`
of levels that leaves the generator alone (a time shift, or a time shift after a translation):
**if** a game tick does to `τ^[k]` of a level of the first period, with any state of the
generator, what it does to the level itself, up to the state of the generator, then `i` game
ticks into the period after `k` periods the level is `τ^[k]` of the level `i` game ticks into
the first, up to the state of the generator. -/
theorem steps_upToRandom_of_map (τ : Level → Level)
    (hτ : ∀ a g, τ (a.withRandom g) = (τ a).withRandom g) {l : Level} {period : ℕ}
    (hc : ∃ g, r.steps period l = (τ l).withRandom g)
    (hinv : ∀ k, ∀ i < period, ∀ g, ∃ g',
      r.step ((τ^[k] (r.steps i l)).withRandom g) =
        (τ^[k] (r.step (r.steps i l))).withRandom g')
    (k i : ℕ) (hi : i ≤ period) :
    ∃ g, r.steps (k * period + i) l = (τ^[k] (r.steps i l)).withRandom g := by
  have hτk : ∀ k a g, τ^[k] (a.withRandom g) = (τ^[k] a).withRandom g := by
    intro k
    induction k with
    | zero => intro a g; rfl
    | succ k ih =>
      intro a g
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hτ, ih]
  have run : ∀ k, (∃ g, r.steps (k * period) l = (τ^[k] l).withRandom g) → ∀ i ≤ period,
      ∃ g, r.steps (k * period + i) l = (τ^[k] (r.steps i l)).withRandom g := by
    intro k hk i hi
    have key := r.steps_rel (fun a b => ∃ g, b = (τ^[k] a).withRandom g) (l := l)
      (l' := r.steps (k * period) l) (m := period) hk
      (fun i hi a ha => by
        obtain ⟨g, rfl⟩ := ha
        exact hinv k i hi g) i hi
    rw [steps_add]
    exact key
  have whole : ∀ k, ∃ g, r.steps (k * period) l = (τ^[k] l).withRandom g := by
    intro k
    induction k with
    | zero => exact ⟨l.random, by rw [Nat.zero_mul]; rfl⟩
    | succ k ih =>
      obtain ⟨g, hg⟩ := run k ih period le_rfl
      obtain ⟨g₁, h₁⟩ := hc
      refine ⟨g, ?_⟩
      rw [Nat.succ_mul, hg, h₁, hτk, Level.withRandom_withRandom, ← Function.iterate_succ_apply]
  exact run k (whole k) i hi

/-- `k` time shifts by one period are one time shift by `k` periods. -/
theorem iterate_shiftStamped (period dc k : ℕ) (l : Level) :
    (fun a : Level => a.shiftStamped period dc)^[k] l =
      l.shiftStamped (k * period) (k * dc) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Level.shiftStamped_shiftStamped, Nat.succ_mul,
      Nat.succ_mul, Nat.add_comm period, Nat.add_comm dc]

/-- From a cycle certificate up to the random number generator to periodicity for ever, **if**
a game tick commutes with the time shift on the levels of one period whatever the state of the
random number generator, up to that state. Then `i` game ticks after `k` periods the level is
the level `i` game ticks into the first period, shifted `k` times, up to the state of the
generator.

The hypothesis holds for a circuit whose random numbers are drawn for sounds only (pistons);
it is false for one whose random numbers decide what happens (a dropper with several filled
slots). It is proved for the levels of `ShiftInvariant.Calm` (plain blocks, redstone
components and pistons; `step_upToRandom` in `Redstone/Lemmas/ShiftInvariant.lean`, which gives
`steps_cycleUpToRandom_take`) and of `ShiftInvariant.Joint`
(`Redstone/Lemmas/ShiftInvariant/Joint.lean`), and for no other level. -/
theorem periodic_upToRandom {l : Level} {period dc : ℕ} (hc : r.CycleUpToRandom l period dc)
    (hinv : ∀ k, ∀ i < period, ∀ g, ∃ g',
      r.step (((r.steps i l).shiftStamped (k * period) (k * dc)).withRandom g) =
        ((r.step (r.steps i l)).shiftStamped (k * period) (k * dc)).withRandom g')
    (k i : ℕ) (hi : i ≤ period) :
    ∃ g, r.steps (k * period + i) l =
      ((r.steps i l).shiftStamped (k * period) (k * dc)).withRandom g := by
  have h := r.steps_upToRandom_of_map (fun a => a.shiftStamped period dc)
    (fun a g => Level.shiftStamped_withRandom a g period dc) hc
    (fun k i hi g => by
      rw [iterate_shiftStamped, iterate_shiftStamped]
      exact hinv k i hi g) k i hi
  rw [iterate_shiftStamped] at h
  exact h

/-- Under the hypothesis of `periodic_upToRandom` the blocks repeat for ever. -/
theorem blockAt_periodic_upToRandom {l : Level} {period dc : ℕ}
    (hc : r.CycleUpToRandom l period dc)
    (hinv : ∀ k, ∀ i < period, ∀ g, ∃ g',
      r.step (((r.steps i l).shiftStamped (k * period) (k * dc)).withRandom g) =
        ((r.step (r.steps i l)).shiftStamped (k * period) (k * dc)).withRandom g')
    (k i : ℕ) (hi : i ≤ period) (p : Pos) :
    (r.steps (k * period + i) l).blockAt p = (r.steps i l).blockAt p := by
  obtain ⟨g, h⟩ := r.periodic_upToRandom hc hinv k i hi
  rw [h]
  rfl

end Rules

end Redstone
