import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# A cycle certificate for clocks with pistons

`Rules.Cycle l period dc` (`formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever.lean`)
says that `period` game ticks take the level `l` to itself moved on in time: every field of the
level is the same, the times shifted. A clock with a piston cannot have such a certificate. Every
stroke of a piston draws a number from the random number generator of the level, for the pitch of
its sound (`Redstone.Component.Piston.nextFloat`), so after one period the generator is in another
state, and `Level.shift` leaves the generator alone.

`CycleUpToRandom l period dc` is the certificate without that field: `period` game ticks take
`l` to itself moved on in time, with *some* state of the random number generator. Everything
else is the same: blocks, block entities, scheduled ticks with their delays and their order,
pending block events, counters.

The certificate was first defined in this file. It is part of the foundation now
(`Rules.CycleUpToRandom` in `formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever.lean`),
and `CycleUpToRandom` here is that one under the rules of the game. The time shift of the
foundation's certificate also moves the time stamps of hoppers (`Level.shiftStamped`); the clocks of
this directory have no hopper, and for them it is `Level.shift` (`Level.shiftStamped_eq_shift`).

Like `Rules.Cycle`, this is one period and not periodicity for ever. To go from one period to
all of them one would need that a game tick commutes with the time shift and, here, that it
does the same whatever the state of the random number generator
(`Rules.periodic_upToRandom` is the conditional statement). Neither is proved.

Used by `StickyPistonClock.lean` and `TwoPistonClock.lean`.
-/

namespace Redstone.Theorems.PistonBasic

/-- `period` game ticks take `l` to itself, moved on in time by `period` game ticks with `dc`
more ticks scheduled, except for the state of the random number generator
(`Rules.CycleUpToRandom` under the rules of the game). -/
abbrev CycleUpToRandom (l : Level) (period dc : ℕ) : Prop := rules.CycleUpToRandom l period dc

/-- After one period the blocks are where they were. -/
theorem CycleUpToRandom.blockAt {l : Level} {period dc : ℕ} (h : CycleUpToRandom l period dc)
    (p : Pos) : (rules.steps period l).blockAt p = l.blockAt p :=
  Rules.CycleUpToRandom.blockAt h p

assert_standard_axioms CycleUpToRandom.blockAt

/-- After one period the model has reached a bound only if it had before. -/
theorem CycleUpToRandom.overflow {l : Level} {period dc : ℕ} (h : CycleUpToRandom l period dc) :
    (rules.steps period l).overflow = l.overflow :=
  Rules.CycleUpToRandom.overflow h

assert_standard_axioms CycleUpToRandom.overflow

end Redstone.Theorems.PistonBasic
