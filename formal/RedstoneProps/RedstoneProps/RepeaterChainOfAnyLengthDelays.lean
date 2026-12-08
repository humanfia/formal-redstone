import RedstoneProps.DiodeTickFollowsInput
import RedstoneProps.SignalIsMaxOverNeighbours
import RedstoneProps.DustLineSettlesFifteenMinusDistance
import RedstoneProps.QuiescentLevelStaysForever.Axioms
import Redstone.Mechanics.Dispatch

/-!
# A chain of repeaters, for every length

`formal/RedstoneProps/RedstoneProps/RepeaterDelayIsTwiceSetting.lean` and `RepeaterPulse.lean` have
single reactions of one repeater: it schedules its tick `2 * delay` game ticks ahead when it
disagrees with its input (`Repeater.checkTickOnNeighbor_schedules`), and its tick switches it
(`Diode.tick_of_off_of_input`, ...). This file takes the step to a chain of `n` repeaters in a
straight line, each reading the one before it, by induction over `n`.

## The chain

`Chain env l p d n s`: for `i < n` the block at `linePos p d i` (the position `i` blocks from
`p` in the horizontal direction `d`) is the repeater `s i`, facing `d.opposite` (its input is
the block before it in the line), and the environment gives repeaters the signal of
`Repeater.repeater` (`rules.env` does at every depth but zero: `signal_rules_env`).

## What is proved

* `shouldTurnOn_of_repeater_behind`: **the input of a repeater whose input is another
  repeater** pointing the same way is that repeater's `powered`: a powered repeater gives 15
  to the block at its output, an unpowered one nothing, and a repeater is neither dust nor a
  conductor, so nothing else is read.
* `atRest_iff`: a chain whose first repeater is told `on` by its input is **at rest** (every
  repeater agrees with its input, `AtRest`) exactly when every repeater of it has
  `powered = on`. At rest, no repeater of the chain reacts to a neighbour update
  (`checkTickOnNeighbor_of_atRest`, from `Diode.checkTickOnNeighbor_of_agrees`).
* `totalDelay_eq`: the delay of the chain, the sum of the delays the repeaters schedule their
  ticks with (`Repeater.getDelay`), is `2 * Σ delay` game ticks.

## Left out: the whole delay as a statement about a run

"A chain of `n` repeaters with delays `d i`, at rest and off, whose input turns on, has its
last repeater on after `2 * Σ d i` game ticks and not before" is **not proved** for every `n`.
By induction it needs, for the level in which the first `k` repeaters have switched, what one
game tick does: the scheduled tick of repeater `k` switches it (`Diode.tick_of_off_of_input`);
`Level.setBlock` with the flags 2 then runs the repeater's `onPlace`
(`Diode.updateNeighborsInFront`: a neighbour update for repeater `k + 1`, which schedules its
tick, and for the five other neighbours of repeater `k + 1`) and shape updates of the six
neighbours of repeater `k`, all through the neighbour updater of
`formal/Redstone/Redstone/Mechanics/Update.lean`. Each of these reactions is small, but that
together they change nothing but repeater `k` and the scheduled ticks is a locality statement about
the engine, the one that the frame rule of
`formal/RedstoneProps/RedstoneProps/FrameRuleFailsAtDistanceTwo.lean` would rest on and that is not
proved. Restricting that locality to straight chains (the fallback the plan names) does not shorten
it: the level around the chain is arbitrary, so the step still has to follow `Level.tick`, the
scheduled-tick queue and the neighbour updater on a level that is not a closed term, where
evaluation by the kernel does not apply and every phase of the game tick needs its own lemma. For
concrete chains the delay is proved by evaluation
(`formal/RedstoneProps/RedstoneProps/RepeaterDelaysOneToFourTicks.lean`, and the repeater lines of
the wire entries of `formal/RedstoneProps`).
-/

namespace Redstone.Component.Repeater

open Dust (linePos linePos_zero linePos_succ_opposite)

/-- A repeater is not a conductor, in any of its states. -/
theorem isConductor_repeater (s : Blocks.Repeater) : (Block.repeater s).isConductor = false := by
  rfl

private theorem get_apply (env : Env) (l : Level) : (get : M Level) env l = (l, l) := rfl

private theorem read_apply (env : Env) (l : Level) : (read : M Env) env l = (env, l) := rfl

/-- **What a diode reads at its input when a repeater is there**: the signal of the block at
the input (a repeater is not dust, whose power would also count), and the level is left as it
is. -/
theorem getInputSignal_of_repeater (f : Direction) (p : Pos) (env : Env) (l : Level)
    (s' : Blocks.Repeater) (hb : l.blockAt (p.step f) = .repeater s') :
    Diode.getInputSignal f p env l = (l.signalAt env (p.step f) f, l) := by
  by_cases h15 : 15 ≤ l.signalAt env (p.step f) f
  · simp [Diode.getInputSignal, Diode.bind_apply, Diode.pure_apply, Level.getSignal,
      Level.getBlock, get_apply, read_apply, h15]
  · simp [Diode.getInputSignal, Diode.bind_apply, Diode.pure_apply, Level.getSignal,
      Level.getBlock, get_apply, read_apply, h15, hb]

/-- The environment gives the repeater `s` its signal. -/
def SignalOK (env : Env) (s : Blocks.Repeater) : Prop :=
  (env.block (.repeater s)).signal = (repeater s).signal

/-- **The input of a repeater behind a repeater.** Let the repeater `s'` at `p.step f` point
the same way as the repeater `s` at `p` (its output is `p`). Then `s` is told to be on exactly
when `s'` is powered, and the level is not changed. -/
theorem shouldTurnOn_of_repeater_behind (s s' : Blocks.Repeater) (p : Pos) (env : Env)
    (l : Level) (hb : l.blockAt (p.step s.facing.toDirection) = .repeater s')
    (hf : s'.facing.toDirection = s.facing.toDirection) (henv : SignalOK env s') :
    (diode s).shouldTurnOn p env l = (s'.powered, l) := by
  have hin := getInputSignal_of_repeater s.facing.toDirection p env l s' hb
  have hsig : l.signalAt env (p.step s.facing.toDirection) s.facing.toDirection =
      if s'.powered = true then 15 else 0 := by
    rw [Level.signalAt_of_not_conductor _ _ _ _ (by rw [hb]; rfl), hb, henv, signal_repeater]
    simp [hf]
  change (Diode.getInputSignal s.facing.toDirection p >>= fun x => pure (decide (x > 0))) env l
    = _
  rw [Diode.bind_apply, hin, hsig, Diode.pure_apply]
  cases s'.powered <;> rfl

/-! ### The chain -/

/-- A straight chain of `n` repeaters from `p` in the horizontal direction `d`, each reading
the one before it. -/
structure Chain (env : Env) (l : Level) (p : Pos) (d : Direction) (n : ℕ)
    (s : ℕ → Blocks.Repeater) : Prop where
  /-- The repeaters are in place. -/
  blocks : ∀ i < n, l.blockAt (linePos p d i) = .repeater (s i)
  /-- Each faces back along the line: its input is the block before it. -/
  facing : ∀ i < n, (s i).facing.toDirection = d.opposite
  /-- The environment gives the repeaters their signal. -/
  signal : ∀ i < n, SignalOK env (s i)

/-- Every repeater of the chain agrees with its input: none of them would schedule a tick. -/
def AtRest (env : Env) (l : Level) (p : Pos) (d : Direction) (n : ℕ)
    (s : ℕ → Blocks.Repeater) : Prop :=
  ∀ i < n, (diode (s i)).shouldTurnOn (linePos p d i) env l = ((s i).powered, l)

variable {env : Env} {l : Level} {p : Pos} {d : Direction} {n : ℕ} {s : ℕ → Blocks.Repeater}

/-- In a chain, the input of repeater `i + 1` is repeater `i`. -/
theorem Chain.shouldTurnOn_succ (h : Chain env l p d n s) {i : ℕ} (hi : i + 1 < n) :
    (diode (s (i + 1))).shouldTurnOn (linePos p d (i + 1)) env l = ((s i).powered, l) := by
  apply shouldTurnOn_of_repeater_behind
  · rw [h.facing (i + 1) hi, linePos_succ_opposite, h.blocks i (by omega)]
  · rw [h.facing (i + 1) hi, h.facing i (by omega)]
  · exact h.signal i (by omega)

/-- **A chain is at rest exactly when every repeater of it has the state its first input
asks for.** If the input of the first repeater says `on`, the chain is at rest if and only if
every repeater has `powered = on`: a chain at rest carries its input unchanged to its end. -/
theorem atRest_iff (h : Chain env l p d n s) (on : Bool)
    (h0 : 0 < n → (diode (s 0)).shouldTurnOn p env l = (on, l)) :
    AtRest env l p d n s ↔ ∀ i < n, (s i).powered = on := by
  constructor
  · intro hr i
    induction i with
    | zero =>
      intro hn
      have := hr 0 hn
      rw [linePos_zero, h0 hn] at this
      exact (Prod.mk.inj this).1.symm
    | succ i ih =>
      intro hi
      have := hr (i + 1) hi
      rw [h.shouldTurnOn_succ hi] at this
      rw [← (Prod.mk.inj this).1, ih (by omega)]
  · intro hp i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [linePos_zero, h0 hi, hp 0 hi]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [h.shouldTurnOn_succ hi, hp j (by omega), hp (j + 1) hi]

/-- **At rest, no repeater of the chain reacts to a neighbour update**, if it is not locked:
`checkTickOnNeighbor` leaves the level as it is. -/
theorem checkTickOnNeighbor_of_atRest (hr : AtRest env l p d n s) {i : ℕ} (hi : i < n)
    (hlock : (diode (s i)).isLocked (linePos p d i) env l = (false, l)) :
    (diode (s i)).checkTickOnNeighbor (linePos p d i) env l = ((), l) :=
  Diode.checkTickOnNeighbor_of_agrees _ _ _ _ hlock (hr i hi)

/-! ### The delay of the chain -/

/-- The sum of the delays, in game ticks, that the first `n` repeaters schedule their ticks
with. -/
def totalDelay (s : ℕ → Blocks.Repeater) (n : ℕ) : ℕ :=
  ((List.range n).map fun i => getDelay (s i)).sum

/-- **The delay of a chain is twice the sum of the `delay` properties** of its repeaters. -/
theorem totalDelay_eq (s : ℕ → Blocks.Repeater) (n : ℕ) :
    totalDelay s n = 2 * ((List.range n).map fun i => (s i).delay.val).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [totalDelay, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil] at ih ⊢
    rw [ih, getDelay_eq]
    ring

/-- The rules of the game give every repeater its signal, at every depth of nesting but
zero. -/
theorem signal_rules_env (depth : ℕ) (s : Blocks.Repeater) :
    SignalOK (rules.env (depth + 1)) s :=
  rfl

end Redstone.Component.Repeater

assert_standard_axioms Redstone.Component.Repeater.getInputSignal_of_repeater
assert_standard_axioms Redstone.Component.Repeater.shouldTurnOn_of_repeater_behind
assert_standard_axioms Redstone.Component.Repeater.Chain.shouldTurnOn_succ
assert_standard_axioms Redstone.Component.Repeater.atRest_iff
assert_standard_axioms Redstone.Component.Repeater.checkTickOnNeighbor_of_atRest
assert_standard_axioms Redstone.Component.Repeater.totalDelay_eq
assert_standard_axioms Redstone.Component.Repeater.signal_rules_env
