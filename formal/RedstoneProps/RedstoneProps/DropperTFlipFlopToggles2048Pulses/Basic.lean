import Mathlib.Tactic.IntervalCases
import RedstoneProps.DropperTFlipFlopToggles
import RedstoneProps.QuiescentLevelStaysForever.Commands

/-!
# The dropper T flip-flop under many pulses: the statement, and the levels between the pulses

The circuit is the one of `formal/RedstoneProps/RedstoneProps/DropperTFlipFlopToggles.lean`: two
droppers facing each other, one piece of redstone, and a trigger of the second dropper gated by a
repeater that the comparator locks. The input is its pulse of four game ticks
(`DropperTFF.schedule`: the lever on before game tick 1, off before game tick 5, 16 game ticks
in all), given again and again, from the state with the item in the first dropper.

**The levels between the pulses** (`canon j`). After `j` pulses the circuit is at rest in the
state with the item in the first dropper if `j` is even (`DropperTFF.itemInFirst`) and in the
second if `j` is odd (`DropperTFF.itemInSecond`), as loaded there, except for three fields: the
game time is `16 j`, `6 j` ticks were scheduled so far, and the random number generator has
been advanced `j` times (`rand j`): the dropper that gives the item away draws one number to
choose the slot, and with one filled slot the choice is the same whatever it draws.

**The statement** (`Toggles`, for every `j` up to the bound of
`formal/RedstoneProps/RedstoneProps/DropperTFlipFlopToggles2048Pulses.lean`): the `j`-th pulse takes
`canon (j - 1)` to `canon j`; so after `j` pulses the item is in the first dropper and the
comparator gives 1 if `j` is even, and the item is in the second dropper and the comparator gives 0
if `j` is odd, the level is quiescent, and no bound of the model was reached.

What this is not: a statement for every number of pulses. The step from `j` to `j + 1` is
checked by evaluation for each `j` separately, because the random number generator is a
different number before every pulse and no lemma says that the circuit does not depend on it
(`ContainerSignal/Overview.lean`, "Not yet proved").
-/

set_option Elab.async false

namespace Redstone.Exhaustive.DropperTFF

open Redstone.Theorems.ContainerSignal.DropperTFF

/-- The random number generator after `j` pulses: advanced once per pulse. -/
def rand (j : ℕ) : JavaRandom := (fun r : JavaRandom => (r.next 31).2)^[j] itemInFirst.random

/-- **The circuit at rest after `j` pulses**, written down from `j`. -/
def canon (j : ℕ) : Level :=
  { (if j % 2 = 0 then itemInFirst else itemInSecond) with
    gameTime := 16 * j
    subTickCount := 6 * j
    random := rand j }

/-- The circuit after `j` pulses, from the state with the item in the first dropper. -/
def process : ℕ → Level
  | 0 => itemInFirst
  | j + 1 => rules.runSchedule schedule (process j)

/-- `j` pulses are the schedule of one pulse played `j` times. -/
theorem process_eq_runSchedule (j : ℕ) :
    process j = rules.runSchedule (List.replicate j schedule).flatten itemInFirst := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ', List.flatten_append, Rules.runSchedule_append, ← ih]
    simp [process]

/-- What is observed after `j` pulses: the item in the first dropper and the comparator at 1
for even `j`, in the second dropper and the comparator at 0 for odd `j` (`DropperTFF.observe`:
items in the first and second dropper, comparator output, gate on, gate locked). -/
def expected (j : ℕ) : Option (ℕ × ℕ × ℕ × Bool × Bool) :=
  some (if j % 2 = 0 then (1, 0, 1, false, true) else (0, 1, 0, false, false))

/-- What is checked on the level after `j` pulses. -/
def shows (l : Level) (j : ℕ) : Bool :=
  decide (observe l = expected j) && l.quiescent && !l.overflow

/-- **The circuit after `j` pulses**: the item where the parity of `j` puts it, the comparator
and the gate accordingly, at rest, no bound of the model reached. -/
structure Shows (l : Level) (j : ℕ) : Prop where
  /-- Items in the two droppers, comparator output, gate on, gate locked. -/
  observed : observe l = expected j
  /-- Nothing is waiting to happen. -/
  quiescent : l.Quiescent
  /-- The model has reached none of its bounds. -/
  noOverflow : l.overflow = false

theorem Shows.of_shows {l : Level} {j : ℕ} (h : shows l j = true) : Shows l j := by
  simp only [shows, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- **One pulse**, from the circuit at rest after `j` pulses. -/
def Pulse (j : ℕ) : Prop :=
  rules.runSchedule schedule (canon j) = canon (j + 1) ∧ Shows (canon (j + 1)) (j + 1)

/-- A pulse checked by evaluation, from a run that `checkpoints` followed. -/
theorem pulse_of_run {j : ℕ} {l : Level} (h : rules.runSchedule schedule (canon j) = l)
    (he : l.beqBlocks (canon (j + 1)) = true) (hr : shows (canon (j + 1)) (j + 1) = true) :
    Pulse j :=
  ⟨h.trans (Level.eq_of_beqBlocks he), Shows.of_shows hr⟩

/-- The circuit loaded is `canon 0`. -/
theorem canon_zero : canon 0 = itemInFirst := rfl

/-- From the pulses to the process: if every pulse from `canon j` with `j < N` is right, then
the circuit after `j` pulses is `canon j` for every `j ≤ N`. -/
theorem process_eq_canon {N : ℕ} (h : ∀ j, j < N → Pulse j) :
    ∀ j, j ≤ N → process j = canon j := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    change rules.runSchedule schedule (process j) = canon (j + 1)
    rw [ih (by omega)]
    exact (h j (by omega)).1

section Commands

open Redstone.Exhaustive.Commands

/-- `tff_pulses a b`, for a range `[a, b)` of `tffPulses`: for every `j` with `a ≤ j < b` the
level `start_j := canon j`, its pulse followed with `checkpoints` (`pulse<j>`, which gives
`pulse<j>_run`), and `pulse_j : Pulse j`; then `pulses_a : ∀ j, a ≤ j → j < b → Pulse j`. The
declarations are in `Redstone.Exhaustive.DropperTFF`. -/
elab "tff_pulses " a:num b:num : command => do
  let (a, b) := (a.getNat, b.getNat)
  tffPulses.check "the dropper T flip-flop" a b
  inNamespace `Redstone.Exhaustive.DropperTFF do
    for j in [a:b] do
      let start := ident s!"start_{j}"
      run (← `(command| def $start : Level := canon $(lit j)))
      addDoc s!"start_{j}" s!"The circuit after {j} pulse{if j == 1 then "" else "s"}."
      run (← `(command| checkpoints $(ident s!"pulse{j}") := schedule from $start))
      run (← `(command|
        theorem $(ident s!"pulse_{j}") : Pulse $(lit j) :=
          pulse_of_run $(ident s!"pulse{j}_run") (by circuit_decide) (by circuit_decide)))
    let v := ident "j"
    let pulses : Array Lean.Term :=
      (List.range (b - a)).toArray.map fun i => ident s!"pulse_{a + i}"
    run (← `(command|
      theorem $(ident s!"pulses_{a}") ($v : ℕ) ($(ident "h1") : $(lit a) ≤ $v)
          ($(ident "h2") : $v < $(lit b)) : Pulse $v := by
        interval_cases $v
        exacts [$pulses,*]))
    run (← `(command| assert_standard_axioms $(ident s!"pulses_{a}")))

/-- `tff_all_pulses`: `checkedPulses := 2048`, the number of pulses of `tffPulses`, and
`all_pulses : ∀ j, j < checkedPulses → Pulse j`, joined from the theorems `pulses_a` of every
range of `tffPulses` by case analysis on the bounds. Each `pulses_a` comes from the file
`DropperTFF/Pulses/P<a>.lean`; the command fails, naming the imports, unless all of them are
imported. -/
elab "tff_all_pulses" : command =>
  inNamespace `Redstone.Exhaustive.DropperTFF do
    let rs := tffPulses.ranges
    requireParts <| rs.map fun (a, _) =>
      (s!"pulses_{a}", s!"RedstoneProps.DropperTFlipFlopToggles2048Pulses.Pulses.P{pad a 4}")
    let total := lit (tffPulses.last + 1)
    let checked := ident "checkedPulses"
    run (← `(command| def $checked : ℕ := $total))
    addDoc "checkedPulses" "The number of pulses that are checked."
    let v := ident "j"
    let hhi := ident "hhi"
    let proof ← tacticSeq <|
      #[← `(tactic| change $v < $total at $hhi:ident)] ++
        (← joinProof v rs (fun a => ident s!"pulses_{a}") (← `((Nat.zero_le $v))))
    run (← `(command|
      theorem $(ident "all_pulses") ($v : ℕ) ($hhi : $v < $checked) : Pulse $v := by
        $proof))
    addDoc "all_pulses" s!"Every pulse from `canon j`, `j < {tffPulses.last + 1}`."
    run (← `(command| assert_standard_axioms $(ident "all_pulses")))

end Commands

end Redstone.Exhaustive.DropperTFF
