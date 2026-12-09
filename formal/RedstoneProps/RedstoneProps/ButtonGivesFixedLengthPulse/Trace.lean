import RedstoneProps.QuiescentLevelStaysForever.Circuit

/-!
# Pulse circuits: output traces

This directory has the theorems about pulse circuits, one circuit per file, and this file has
what they share. A pulse circuit is described by its *output trace*: what the output is after
each game tick of a run. `after` is that trace, as a list, for the game ticks one asks for; the
theorems state it for every game tick of a run, so a pulse length is read off as the number of
consecutive entries that are on.

## The circuits

* `ButtonPulse.lean`: a button and dust. A stone button gives 20 game ticks, a wooden one 30;
  a second press is ignored.
* `RepeaterStretch.lean`: lever, repeater, dust. A pulse of one game tick comes out
  `2 * delay` game ticks long, for the four delays.
* `ComparatorLimiter.lean`: a comparator in subtraction mode with a repeater at its side. One
  pulse of `2 * delay` game ticks for the delays 2 to 4, none for the delay 1, none on the
  falling edge.
* `Monostable.lean`: an inverting torch and a repeater into the block of the output torch (the
  rising-edge detector). One pulse of `2 * delay - 2` game ticks for the delays 3 and 4, none
  for 1 and 2, none on the falling edge.
* `FallingEdgeLock.lean`: a repeater locked by a second one and fed through a third. No pulse
  on the rising edge, one of 2 game ticks, 4 game ticks after the falling edge.
* `LockLimiter.lean`: the same behind an inverting torch, which is the pulse limiter built on a
  locked repeater. One pulse of 2 game ticks, 6 game ticks after the rising edge, however long
  the input stays on, and none on the falling edge; an input of 2 game ticks gives no pulse,
  and one of 4 game ticks leaves the output locked on.
* `LockLimiterDelays.lean`: the same limiter with the delay 2 on the delaying repeater or on
  the output repeater. The first changes nothing in the pulse; the second gives a pulse of 4
  game ticks, 8 game ticks after the rising edge; both jam on an input of the wrong length.
* `PistonLimiter.lean`: the line runs through a block on a sticky piston, which the input
  itself pushes away. One pulse of 2 game ticks, 4 game ticks after the rising edge, none on
  the falling edge; an input of 2 game ticks makes the piston leave the block behind, and the
  line stays cut.
* `DualEdge.lean`: an observer watching dust. One pulse of 2 game ticks on each edge.
* `BlockDualEdge.lean`: a block of redstone on a sticky piston, dust along its two cells and
  an inverting torch: no observer. One pulse of 2 game ticks, 3 game ticks after each edge.
* `RepeaterExtender.lean`: the input OR the input delayed by two repeaters. The output is
  longer than the input by the delay of the chain; there is a gap when the input is shorter
  than the chain.
* `FadeOutExtender.lean`: two comparators and four pieces of dust in a loop. The powers lap by
  lap; the output outlasts the input by exactly 30 game ticks.

* `FadeOutLonger.lean`: the same loop with three and with four pieces of dust at each end. The
  signal loses 4 and 6 with every lap, and the output outlasts the input by 14 and by 10 game
  ticks: a longer loop gives a shorter extension.
* `TorchFallingEdge.lean`: four torches, four blocks and five pieces of dust: no repeater,
  comparator, observer or piston. No pulse on the rising edge, one of 6 game ticks on the
  falling edge.

The generic lemmas that go with them are in
`formal/RedstoneProps/RedstoneProps/ButtonPowersNeighboursWhilePressed.lean` and
`formal/RedstoneProps/RedstoneProps/DiodeTickFollowsInput.lean`.

Every pulse length is a statement about a concrete run: an input of a given length (or one
that stays on, with "for ever" through `Level.Quiescent`). No theorem here quantifies over the
length of the input.

## Not yet proved

* **Other pulse limiters built on a locked repeater.** `LockLimiter.lean` has the delay 1 on
  all three repeaters and `LockLimiterDelays.lean` the delay 2 on one of two of them; both jam
  on an input of a certain length. The other combinations of delays, and a variant that does
  not jam, were not written.
* **Pulse limiters that cut a line of dust with a piston.** `PistonLimiter.lean` cuts a line of
  repeaters by moving a solid block out of it; the layout that takes away the block under a
  piece of dust was not written (the dust would drop as an item, which is an entity).
* **A dual-edge detector made of the rising-edge and the falling-edge detector joined.** Not
  written. `BlockDualEdge.lean` is a dual-edge detector without an observer, built on a moving
  block of redstone instead. `TorchFallingEdge.lean` is the falling-edge detector made of
  torches only; an input that goes off again less than six game ticks after it went on is not
  proved for it.
* **The fade-out extender as a function of the loop.** Three loops are proved, with two, three
  and four pieces of dust at each end (`FadeOutExtender.lean`, `FadeOutLonger.lean`); that the
  loss per lap is `2 (n - 1)` for `n` pieces at each end is read off them and not proved for
  every `n`. Loops whose two ends differ in length were not built.
* **A wooden button held down by an arrow.** The arrow is an entity; entity motion is `Float`,
  which the kernel cannot evaluate (`formal/RedstoneProps/README.md`).
* The dropper-and-hopper pulse extender, the T flip-flops and pulse dividers, and the observer
  chains that multiply a pulse belong to the units about item circuits, memory and observers.

**The clock used in the docstrings of this directory.** *Time `k`* is the level after game tick
`k`, that is `rules.runSchedule (schedule.take k) circuit`. An input that arrives before game
tick `k + 1` (entry `k` of the schedule) acts at time `k`: the level after game tick `k + 1` is
the first that shows it. A scheduled tick with delay `d`, scheduled at time `k`, runs in game
tick `k + d`. So a button pressed at time 0 and released in game tick 20 is on after the game
ticks 1 to 19 and off after game tick 20: a pulse of 20 game ticks, from time 0 to time 20.
One redstone tick is two game ticks.

The observations are block states: whether a lever, a button, a repeater, a comparator, a
torch or an observer is on, and the power of a piece of redstone dust (`Level.dustPower`).
Each of them is `none` when the block is not there, so that an output that is off
(`some false`, `some 0`) is a block in its place that is off, never a block that has gone.

`rw_runs name a b` rewrites with the lemmas `name_run_a`, ..., `name_run_b` of the command
`checkpoints`, one after the other; it fails if one of them does not occur in the goal.
`simp_runs name a b` rewrites with the same lemmas in one `simp only`, for long runs.
-/

namespace Redstone.Theorems.Pulse

/-- What `obs` sees after each of the game ticks `ks` of the schedule `s` played from `l`. -/
def after {α : Type} (obs : Level → α) (s : Schedule) (l : Level) (ks : List ℕ) : List α :=
  ks.map fun k => obs (rules.runSchedule (s.take k) l)

/-- Is the lever at `p` switched on? `none` if there is no lever at `p`; the same for the
readers below. -/
def leverOn (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p with
  | .lever s => some s.powered
  | _ => none

/-- Is the button at `p` pressed? -/
def buttonPressed (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p with
  | .button _ s => some s.powered
  | _ => none

/-- Is the repeater at `p` powered? -/
def repeaterOn (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p with
  | .repeater s => some s.powered
  | _ => none

/-- Is the repeater at `p` locked? -/
def repeaterLocked (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p with
  | .repeater s => some s.locked
  | _ => none

/-- Is the comparator at `p` powered? -/
def comparatorOn (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p with
  | .comparator s => some s.powered
  | _ => none

/-- Is the redstone torch at `p` lit? -/
def torchLit (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p with
  | .redstoneTorch s => some s.lit
  | .redstoneWallTorch s => some s.lit
  | _ => none

/-- Is the observer at `p` powered? -/
def observerOn (l : Level) (p : Pos) : Option Bool :=
  match l.blockAt p with
  | .observer s => some s.powered
  | _ => none

open Lean Elab Tactic in
/-- `rw_runs name a b` rewrites with `name_run_a`, ..., `name_run_b`, the lemmas of
`checkpoints name := ...` about the levels after the game ticks `a` to `b`. Every one of them
has to occur in the goal. -/
elab "rw_runs " name:ident a:num b:num : tactic => do
  unless a.getNat ≤ b.getNat do
    throwError "rw_runs: the first game tick ({a.getNat}) is after the last ({b.getNat})"
  for k in [a.getNat : b.getNat + 1] do
    let run := mkIdentFrom name (name.getId.appendAfter s!"_run_{k}")
    evalTactic (← `(tactic| rw [$run:ident]))

open Lean Elab Tactic in
/-- `simp_runs name a b` rewrites with `name_run_a`, ..., `name_run_b` as `rw_runs` does, but
with one `simp only` over the goal instead of one `rw` for each lemma, and without checking that
every one of them occurs. For a long run: the `rw` of each lemma goes through the whole goal
again, and for the 520 game ticks of `FullStackThroughHopperFollowsFormula.lean` that is more
than the heartbeats allow (on Lean/Mathlib 4.36.0). Like `simp only`, it also runs the default
simprocs. -/
elab "simp_runs " name:ident a:num b:num : tactic => do
  unless a.getNat ≤ b.getNat do
    throwError "simp_runs: the first game tick ({a.getNat}) is after the last ({b.getNat})"
  let runs ← (List.range' a.getNat (b.getNat + 1 - a.getNat)).toArray.mapM fun k =>
    `(Lean.Parser.Tactic.simpLemma|
      $(mkIdentFrom name (name.getId.appendAfter s!"_run_{k}")):ident)
  evalTactic (← `(tactic| simp only [$runs,*]))

end Redstone.Theorems.Pulse
