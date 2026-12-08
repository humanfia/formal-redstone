import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# Cycle certificates for levels with hoppers

A cycle certificate `Rules.Cycle` says that one period takes a level to itself, shifted in
time by `Level.shift`. That shift moves the game time and the due times of scheduled ticks,
and leaves the block entities alone. A hopper records the game time at which it was last
ticked (`tickedGameTime`), so a level with a hopper never comes back to itself in that sense,
and `Rules.Cycle` is false for every clock made of hoppers
(`Bounce.not_cycle_without_stamps` is an instance).

The shift that moves the time stamps too, and the certificate with it, were first defined in
this file. They are part of the foundation now (`Level.shiftStamped`, `Rules.CycleStamped`,
`Rules.steps_commute`, `Rules.periodic_of_commute` in
`formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever.lean`), and this file keeps the names
the hopper theorems use: `shift l dt dc` is `l.shiftStamped dt dc`, and `Cycle` is
`rules.CycleStamped`. The stamp is only ever compared with the stamp of another hopper
(`Container.tryMoveInItem`: a hopper that receives an item while empty waits 7 game ticks, not 8, if
it was ticked no earlier than the sender), so a level and its shift behave alike; that last claim is
proved, for levels of hoppers and containers, in
`formal/RedstoneProps/RedstoneProps/ShiftInvarianceWithHoppers.lean`
(`ShiftInvariant.Depot.step_shiftStamped`).

As in the foundation, a certificate is one period, checked by comparing two checkpoints. It is
*not* a proof that the level repeats for ever. `periodic_of_commute` is the conditional
statement, for any shift: if a game tick commutes with the shift on the levels of one period,
the level after `k` periods is the level shifted `k` times. Its hypothesis is proved for the
levels of hoppers and containers of `ShiftInvariant.Depot`
(`ShiftInvariant.Depot.steps_cycleStamped`; `ForeverBounce.lean` uses it), and for no level
that has redstone components next to its hoppers.

The shift of the foundation moves the stamp of every hopper of the level; the one this file
had moved those of the ticking block entities, once for each time a position was listed. The
two agree on every level the game can be in.
-/

namespace Redstone.Theorems.Hopper

/-- The block entity with its time stamp moved on by `dt` game ticks, if it is a hopper. -/
abbrev shiftStamp (dt : ℕ) : BlockEntity → BlockEntity := BlockEntity.shiftStamp dt

/-- The same level `dt` game ticks later, after `dc` more ticks have been scheduled:
`Level.shift`, and the time stamp of every hopper moved on by `dt` as well
(`Level.shiftStamped`). -/
abbrev shift (l : Level) (dt dc : ℕ) : Level := l.shiftStamped dt dc

theorem blockAt_shift (l : Level) (dt dc : ℕ) : (shift l dt dc).blockAt = l.blockAt := rfl

theorem world_shift (l : Level) (dt dc : ℕ) : (shift l dt dc).world = l.world := rfl

theorem overflow_shift (l : Level) (dt dc : ℕ) : (shift l dt dc).overflow = l.overflow := rfl

theorem gameTime_shift (l : Level) (dt dc : ℕ) : (shift l dt dc).gameTime = l.gameTime + dt :=
  rfl

/-- A **cycle certificate with hopper time stamps** (`Rules.CycleStamped` under the rules of
the game): `period` game ticks take the level `l` to itself, shifted in time by the period
(`shift`), with `dc` more ticks scheduled. For checkpoints this is one comparison:
`Level.eq_of_beqBlocks (by circuit_decide)`.

It says that the level repeats once; see `periodic_of_commute`. -/
abbrev Cycle (l : Level) (period dc : ℕ) : Prop := rules.CycleStamped l period dc

/-- If a game tick commutes with a map `σ` of levels on the first `m` levels of the run from
`l`, then so do `i` game ticks, for `i` up to `m` (`Rules.steps_commute`). -/
theorem steps_commute (r : Rules) (σ : Level → Level) {l : Level} {m : ℕ}
    (hinv : ∀ i < m, r.step (σ (r.steps i l)) = σ (r.step (r.steps i l))) (i : ℕ) (hi : i ≤ m) :
    r.steps i (σ l) = σ (r.steps i l) :=
  r.steps_commute σ hinv i hi

/-- From a cycle certificate to periodicity for ever, for any shift `σ` of levels
(`Rules.periodic_of_commute`): **if** a game tick commutes with every iterate of `σ` on the
levels of one period, then the level after `k` periods is the level shifted `k` times. With
`σ := (shift · period dc)` and a `Cycle` this is the statement for a clock of hoppers; the
hypothesis is not proved here. -/
theorem periodic_of_commute (r : Rules) (σ : Level → Level) {l : Level} {period : ℕ}
    (hc : r.steps period l = σ l)
    (hinv : ∀ k, ∀ i < period, r.step (σ^[k] (r.steps i l)) = σ^[k] (r.step (r.steps i l)))
    (k : ℕ) : r.steps (k * period) l = σ^[k] l :=
  r.periodic_of_commute σ hc hinv k

assert_standard_axioms blockAt_shift
assert_standard_axioms world_shift
assert_standard_axioms overflow_shift
assert_standard_axioms gameTime_shift
assert_standard_axioms steps_commute
assert_standard_axioms periodic_of_commute

end Redstone.Theorems.Hopper
