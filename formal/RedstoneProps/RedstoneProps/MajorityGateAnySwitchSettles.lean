import RedstoneProps.MajorityGateTruthTable

/-!
# The majority gate: the other sixteen switches of one lever

`formal/RedstoneProps/RedstoneProps/MajorityGateTruthTable.lean` has the gate (three NOR gates into
a fourth; the layout is explained there) and proves its truth table along one round of eight
switches. A gate with three inputs has 24 switches of one lever: each of the three levers on and
off, for each of the four states of the other two. This file makes the sixteen that the first round
does not make, in one round on the same level:

  000 → 010 → 110 → 100 → 101 → 100 → 000 → 001 → 011 → 001 → 101 → 111 → 110 → 111 → 011 →
  010 → 000

(the levers in the order A, B, C; one lever at a time, six game ticks apart).

What is proved, about the real rules of the model:

* `all_switches`: the eight switches of the first round and the sixteen of this one are all 24
  switches of one lever, each once.
* `others`: six game ticks after each of the sixteen switches the levers are in the state the
  round names, the output torch is lit exactly when at least two levers are on, and the level is
  at rest.
* `others_agrees`: the blocks reached for a combination are those the first round reaches for
  it (`Majority3.settled`), so the two rounds are about the same eight levels at rest.
* `trace`: whether the output torch is lit after each of the 96 game ticks. A change of the
  output shows in the fourth game tick of the switch, as in the first round, and in no switch
  does the output change and change back: the gate has no glitch on any switch of one lever.
* `back_to_start`: after the round the blocks are those the circuit was built with.

So with `Majority3.lean` the largest delay over **all** switches of one lever from a level at
rest is four game ticks. Not proved: switches of several levers in one game tick, and switches
that arrive before the gate has settled.
-/

set_option Elab.async false

namespace Redstone.Theorems.Logic.Majority3Others

open Redstone.Theorems.Pulse
open Majority3 (circuit leverA leverB leverC leverAState leverBState leverCState inputs output
  expected lit majority)

/-- One lever is used and six game ticks pass. -/
def step (p : Pos) : Schedule := .first [.use p .up] 6

/-- The sixteen switches: B, A, B, C, C, A, C, B, B, A, B, C, C, A, C, B. -/
def schedule : Schedule :=
  step leverB ++ step leverA ++ step leverB ++ step leverC ++ step leverC ++ step leverA ++
    step leverC ++ step leverB ++ step leverB ++ step leverA ++ step leverB ++ step leverC ++
    step leverC ++ step leverA ++ step leverC ++ step leverB

checkpoints state := schedule from circuit

/-- The states of the levers A, B, C after each of the sixteen switches. -/
def combinations : List (Bool × Bool × Bool) :=
  [(false, true, false), (true, true, false), (true, false, false), (true, false, true),
    (true, false, false), (false, false, false), (false, false, true), (false, true, true),
    (false, false, true), (true, false, true), (true, true, true), (true, true, false),
    (true, true, true), (false, true, true), (false, true, false), (false, false, false)]

/-- The switches of a round that starts with all levers off and goes through `cs`. -/
def switchesOf (cs : List (Bool × Bool × Bool)) :
    List ((Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
  ((false, false, false) :: cs).zip cs

/-- The combinations of the round of `Majority3.lean`: 100, 110, 010, 011, 111, 101, 001,
000. -/
def firstRound : List (Bool × Bool × Bool) :=
  [(true, false, false), (true, true, false), (false, true, false), (false, true, true),
    (true, true, true), (true, false, true), (false, false, true), (false, false, false)]

/-- Do the two combinations differ in exactly one lever? -/
def oneLever (x y : Bool × Bool × Bool) : Bool :=
  ((x.1 != y.1).toNat + (x.2.1 != y.2.1).toNat + (x.2.2 != y.2.2).toNat) == 1

/-- The eight combinations of three levers. -/
def allCombinations : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
    (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

/-- The switches of the two rounds together. -/
def switches : List ((Bool × Bool × Bool) × (Bool × Bool × Bool)) :=
  switchesOf firstRound ++ switchesOf combinations

/-- **The two rounds make every switch of one lever, each once.** Every pair of combinations
that differ in one lever is a switch of the first round or of this one; there are 24 switches,
and no switch is made twice. -/
theorem all_switches :
    (allCombinations.all fun x => allCombinations.all fun y =>
        !oneLever x y || switches.contains (x, y)) = true ∧
      switches.length = 24 ∧ switches.eraseDups.length = 24 := by
  circuit_decide

assert_standard_axioms all_switches

/-- Is the level at rest? -/
def atRest (l : Level) : Bool := decide l.Quiescent

/-- What is observed six game ticks after a switch: the levers, the output, and whether the
level is at rest. -/
def observe (l : Level) : List Block × Block × Bool := (inputs l, output l, atRest l)

/-- **The sixteen switches.** Six game ticks after each switch the levers are in the state of
`combinations`, the output torch is lit exactly when at least two of them are on, and the level
is at rest. -/
theorem others :
    after observe schedule circuit [6, 12, 18, 24, 30, 36, 42, 48, 54, 60, 66, 72, 78, 84, 90,
        96] =
        combinations.map (fun c =>
          ([leverAState c.1, leverBState c.2.1, leverCState c.2.2], expected c.1 c.2.1 c.2.2,
            true)) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  simp only [after, List.map_cons, List.map_nil]
  rw [state_run_6, state_run_12, state_run_18, state_run_24, state_run_30, state_run_36,
    state_run_42, state_run_48, state_run_54, state_run_60, state_run_66, state_run_72,
    state_run_78, state_run_84, state_run_90, state_run_96, state_run]
  circuit_decide

assert_standard_axioms others

/-- **The same levels as the first round.** For each combination, the blocks this round reaches
are the blocks of `Majority3.settled`, the level at rest of the truth table. -/
theorem others_agrees :
    (rules.runSchedule (schedule.take 6) circuit).world =
        (Majority3.settled false true false).world ∧
      (rules.runSchedule (schedule.take 12) circuit).world =
        (Majority3.settled true true false).world ∧
      (rules.runSchedule (schedule.take 18) circuit).world =
        (Majority3.settled true false false).world ∧
      (rules.runSchedule (schedule.take 24) circuit).world =
        (Majority3.settled true false true).world ∧
      (rules.runSchedule (schedule.take 30) circuit).world =
        (Majority3.settled true false false).world ∧
      (rules.runSchedule (schedule.take 36) circuit).world =
        (Majority3.settled false false false).world ∧
      (rules.runSchedule (schedule.take 42) circuit).world =
        (Majority3.settled false false true).world ∧
      (rules.runSchedule (schedule.take 48) circuit).world =
        (Majority3.settled false true true).world ∧
      (rules.runSchedule (schedule.take 54) circuit).world =
        (Majority3.settled false false true).world ∧
      (rules.runSchedule (schedule.take 60) circuit).world =
        (Majority3.settled true false true).world ∧
      (rules.runSchedule (schedule.take 66) circuit).world =
        (Majority3.settled true true true).world ∧
      (rules.runSchedule (schedule.take 72) circuit).world =
        (Majority3.settled true true false).world ∧
      (rules.runSchedule (schedule.take 78) circuit).world =
        (Majority3.settled true true true).world ∧
      (rules.runSchedule (schedule.take 84) circuit).world =
        (Majority3.settled false true true).world ∧
      (rules.runSchedule (schedule.take 90) circuit).world =
        (Majority3.settled false true false).world ∧
      (rules.runSchedule (schedule.take 96) circuit).world =
        (Majority3.settled false false false).world := by
  simp only [Majority3.settled]
  rw [state_run_6, state_run_12, state_run_18, state_run_24, state_run_30, state_run_36,
    state_run_42, state_run_48, state_run_54, state_run_60, state_run_66, state_run_72,
    state_run_78, state_run_84, state_run_90, state_run_96, Majority3.state_run_6,
    Majority3.state_run_12, Majority3.state_run_18, Majority3.state_run_24,
    Majority3.state_run_30, Majority3.state_run_36, Majority3.state_run_42]
  circuit_decide

assert_standard_axioms others_agrees

/-- The output after the six game ticks of a switch that takes the majority from `old` to
`new`: the old value for three game ticks, the new value from the fourth. -/
def switchTrace (old new : Bool) : List Bool := [old, old, old, new, new, new]

/-- **The round, game tick by game tick.** Whether the output torch is lit after each of the 96
game ticks: in every switch the old value of the majority for three game ticks and the new one
from the fourth on. Where the majority does not change the output does not move. -/
theorem trace :
    after lit schedule circuit (List.range' 1 96) =
        (switchesOf combinations).flatMap (fun s =>
          switchTrace (majority s.1.1 s.1.2.1 s.1.2.2) (majority s.2.1 s.2.2.1 s.2.2.2)) ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [show List.range' 1 96 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41,
    42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
    65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87,
    88, 89, 90, 91, 92, 93, 94, 95, 96] from by decide]
  simp only [after, List.map_cons, List.map_nil]
  rw_runs state 1 96
  rw [state_run]
  circuit_decide

assert_standard_axioms trace

/-- **Back to the start.** After the round the blocks are those the circuit was built with and
the level is at rest. -/
theorem back_to_start :
    (rules.runSchedule schedule circuit).world = circuit.world ∧
      (rules.runSchedule schedule circuit).Quiescent ∧
      (rules.runSchedule schedule circuit).overflow = false := by
  rw [state_run]
  circuit_decide

assert_standard_axioms back_to_start

end Redstone.Theorems.Logic.Majority3Others
