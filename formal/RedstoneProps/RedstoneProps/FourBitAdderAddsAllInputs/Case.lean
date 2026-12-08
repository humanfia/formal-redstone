import Mathlib.Tactic.IntervalCases
import RedstoneProps.FourBitAdderAddsAllInputs.Settled
import RedstoneProps.QuiescentLevelStaysForever.Commands

/-!
# One input of the 4-bit adder: the statement, and the commands that prove it

The statement about one input `(a, b, c)` of the 4-bit ripple-carry adder
(`formal/RedstoneProps/RedstoneProps/FourBitAdderAdds.lean`), the lemma that reads it off a run that
`checkpoints` has followed to rest, and the commands that write the 512 runs:

* `Sums a b c n`: the levers of the bits of `a` and `b` that are set, and the lever of the carry
  in if `c` is set, are used on the circuit at rest; after `31 + n` game ticks the five lamps
  show `a + b + c` (`LampsShow`: every lamp is in its place, lit or dark as its bit says), every
  block is the block of the canonical level `settled a b c`, the level is at rest, and the
  model has reached no bound.
* `adder_case a b c` (with `c` written `0` or `1`) finds, with compiled code, the number `k` of
  game ticks after which the run from the circuit at rest is at rest again, follows these `k`
  game ticks with `checkpoints` (one kernel evaluation per game tick), and proves
  `case_a_b_c : ∀ n, Sums a b c n`. Compiled code only proposes `k` and the checkpoints.
* `adder_row a c` does that for the sixteen `b` and proves
  `row_a_c : ∀ b < 16, ∀ n, Sums a b c n`.
* `Flips a b c i n`, `flip_case a b c i` and `flip_row a b c`: the same for the run that starts
  from the canonical level `settled a b c` and uses the lever number `i` (`lever i`: 0 to 3 the
  bits of `a`, 4 to 7 the bits of `b`, 8 the carry in). After `flipTicks + n` game ticks every
  block is the block of the canonical level of the new input.
* `flip_join a` joins the 32 theorems of `flip_row a b c` into
  `flipsA_a : ∀ b < 16, ∀ c, ∀ i < 9, ∀ n, Flips a b c i n`.

The commands declare in `Redstone.Exhaustive.FourBitAdder` with `Elab.async` off, so a file of
runs is its import and one command.

Left out: nothing of the rules; what the statements do not say is in `Table.lean` and
`Flips.lean`.
-/

set_option Elab.async false

namespace Redstone.Exhaustive.FourBitAdder

open Lean Elab Command
open Redstone.Exhaustive.Commands (inNamespace requireParts pad)
open Redstone.Theorems.Arithmetic Redstone.Theorems.Arithmetic.FourBitAdder

/-- The game ticks of the statement about a run from the circuit at rest: no input needs more
(`15 + 0` with carry in needs all of them). -/
def sumTicks : ℕ := 31

/-- The level `sumTicks + n` game ticks after the levers of the input `(a, b, c)` were used on
the circuit at rest. -/
def after (a b : ℕ) (c : Bool) (n : ℕ) : Level :=
  rules.runSchedule (.first (inputs a b c) (sumTicks + n)) circuit

/-- What is checked on a level that should be the adder at rest with the input `(a, b, c)`:
the lamps show `sum`, the blocks are those of the canonical level, the level is at rest, and
the model has reached no bound. -/
def rests (l : Level) (a b : ℕ) (c : Bool) (sum : ℕ) : Bool :=
  decide (LampsShow l lamps sum) && decide (l.world = (settled a b c).world) && l.quiescent &&
    !l.overflow

/-- The statement about a level that `rests` checks. -/
structure Rests (l : Level) (a b : ℕ) (c : Bool) (sum : ℕ) : Prop where
  /-- The five lamps are in their places and show the sum in binary (`LampsShow`). -/
  shows : LampsShow l lamps sum
  /-- Every block is the block of the canonical level of the input. -/
  world : l.world = (settled a b c).world
  /-- Nothing in the level is waiting to happen: it stays as it is for ever. -/
  quiescent : l.Quiescent
  /-- The model has reached none of its bounds. -/
  overflow : l.overflow = false

theorem Rests.of_rests {l : Level} {a b : ℕ} {c : Bool} {sum : ℕ}
    (h : rests l a b c sum = true) : Rests l a b c sum := by
  simp only [rests, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The number the lamps read (`reading`, which counts a missing lamp as dark) is the sum. -/
theorem Rests.reading {l : Level} {a b : ℕ} {c : Bool} {sum : ℕ} (h : Rests l a b c sum) :
    reading l lamps = sum :=
  reading_of_lampsShow h.shows

theorem Rests.advance {l : Level} {a b : ℕ} {c : Bool} {sum : ℕ} (h : Rests l a b c sum)
    (n : ℕ) : Rests (l.advance n) a b c sum :=
  ⟨by rw [lampsShow_advance]; exact h.shows, by rw [Level.world_advance, h.world],
    h.quiescent.advance n, by rw [Level.overflow_advance, h.overflow]⟩

/-- **One row of the truth table.** After `31 + n` game ticks the adder rests with the input
`(a, b, c)` and shows `a + b + c`. -/
def Sums (a b : ℕ) (c : Bool) (n : ℕ) : Prop :=
  Rests (after a b c n) a b c (a + b + c.toNat)

/-- From a run followed to rest to the statement for ever: if `k` game ticks, at most 31, take
the circuit with the levers of `(a, b, c)` used to a level that `rests` accepts, then
`Sums a b c n` for every `n`. -/
theorem sums_of_run {a b : ℕ} {c : Bool} {k : ℕ} {l : Level}
    (hk : (decide (0 < k) && decide (k ≤ sumTicks)) = true)
    (h : rules.runSchedule (Schedule.first (inputs a b c) k) circuit = l)
    (hr : rests l a b c (a + b + c.toNat) = true) (n : ℕ) : Sums a b c n := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  have hr := Rests.of_rests hr
  have h' := runSchedule_first_of_quiescent (m := sumTicks - k + n) hk.1 h hr.quiescent
  rw [show k + (sumTicks - k + n) = sumTicks + n by omega] at h'
  unfold Sums after
  rw [h']
  exact hr.advance _

/-- The nine levers: 0 to 3 the bits of `a`, 4 to 7 the bits of `b`, 8 the carry in. -/
def levers : List Pos := leversA ++ leversB ++ [leverC]

/-- The lever number `i`. -/
def lever (i : ℕ) : Pos := levers.getD i leverC

/-- The input after the lever number `i` is used. -/
def flip (a b : ℕ) (c : Bool) (i : ℕ) : ℕ × ℕ × Bool :=
  if i < 4 then (a ^^^ 2 ^ i, b, c) else if i < 8 then (a, b ^^^ 2 ^ (i - 4), c) else (a, b, !c)

/-- The game ticks of the statement about one lever used on the adder at rest: no such run
needs more. -/
def flipTicks : ℕ := 33

/-- The level `flipTicks + n` game ticks after the lever number `i` was used on the canonical
level of the input `(a, b, c)`. -/
def afterFlip (a b : ℕ) (c : Bool) (i n : ℕ) : Level :=
  rules.runSchedule (.first [.use (lever i) .south] (flipTicks + n)) (settled a b c)

/-- **One lever.** The lever number `i` is used on the canonical level of the input
`(a, b, c)`; after `33 + n` game ticks the adder rests with the new input and shows its
sum. -/
def Flips (a b : ℕ) (c : Bool) (i n : ℕ) : Prop :=
  Rests (afterFlip a b c i n) (flip a b c i).1 (flip a b c i).2.1 (flip a b c i).2.2
    ((flip a b c i).1 + (flip a b c i).2.1 + (flip a b c i).2.2.toNat)

theorem flips_of_run {a b : ℕ} {c : Bool} {i k : ℕ} {l : Level}
    (hk : (decide (0 < k) && decide (k ≤ flipTicks)) = true)
    (h : rules.runSchedule (Schedule.first [.use (lever i) .south] k) (settled a b c) = l)
    (hr : rests l (flip a b c i).1 (flip a b c i).2.1 (flip a b c i).2.2
      ((flip a b c i).1 + (flip a b c i).2.1 + (flip a b c i).2.2.toNat) = true) (n : ℕ) :
    Flips a b c i n := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  have hr := Rests.of_rests hr
  have h' := runSchedule_first_of_quiescent (m := flipTicks - k + n) hk.1 h hr.quiescent
  rw [show k + (flipTicks - k + n) = flipTicks + n by omega] at h'
  unfold Flips afterFlip
  rw [h']
  exact hr.advance _

/-- The number of game ticks, at least one, after which the level `l` with the inputs `is` is
at rest; 100 if it is not at rest by then. Compiled code runs this to propose the length of a
run; no theorem depends on it. -/
def settleTicks (is : List Input) (l : Level) : ℕ :=
  go 99 (rules.stepWith is l) 1
where
  go : ℕ → Level → ℕ → ℕ
    | 0, _, k => k
    | fuel + 1, l, k => if l.quiescent then k else go fuel (rules.step l) (k + 1)

private unsafe def evalNatUnsafe (e : Expr) : MetaM ℕ :=
  Meta.evalExpr ℕ (mkConst ``Nat) e

/-- Runs compiled code for a closed term of type `ℕ`. -/
@[implemented_by evalNatUnsafe]
private opaque evalNat (e : Expr) : MetaM ℕ

/-- The value of the closed term `t : ℕ`, by compiled code. -/
private def runNat (t : Term) : CommandElabM ℕ :=
  liftTermElabM do
    let e ← Term.elabTermEnsuringType t (mkConst ``Nat)
    Term.synthesizeSyntheticMVarsNoPostponing
    evalNat (← instantiateMVars e)

private def boolTerm (c : ℕ) : CommandElabM Term :=
  if c = 0 then `(Bool.false) else `(Bool.true)

private def name (s : String) : Ident := mkIdent (Name.mkSimple s)

/-- `adder_case a b c`, with `c` written `0` or `1`: the run of the input `(a, b, c)` from the
circuit at rest, followed by `checkpoints` until it is at rest, and
`case_a_b_c : ∀ n, Sums a b c n`. -/
elab "adder_case " a:num b:num c:num : command =>
  inNamespace `Redstone.Exhaustive.FourBitAdder do
    let cT ← boolTerm c.getNat
    let k ← runNat (← `(settleTicks (inputs $a $b $cT) circuit))
    let tag := s!"{a.getNat}_{b.getNat}_{c.getNat}"
    let kLit := Syntax.mkNumLit (toString k)
    let sched := name s!"schedule_{tag}"
    let run := name s!"run_{tag}"
    let case := name s!"case_{tag}"
    elabCommand (← `(command|
      def $sched : Redstone.Schedule := Redstone.Schedule.first (inputs $a $b $cT) $kLit))
    elabCommand (← `(command|
      checkpoints $run := $sched from
        $(mkIdent ``Redstone.Theorems.Arithmetic.FourBitAdder.circuit)))
    elabCommand (← `(command|
      theorem $case (n : ℕ) : Sums $a $b $cT n :=
        sums_of_run (k := $kLit) (by decide) $(name s!"run_{tag}_run") (by circuit_decide) n))
    elabCommand (← `(command| assert_standard_axioms $case))

/-- `adder_row a c`: `adder_case a b c` for the sixteen `b`, and
`row_a_c : ∀ b < 16, ∀ n, Sums a b c n`. -/
elab "adder_row " a:num c:num : command =>
  inNamespace `Redstone.Exhaustive.FourBitAdder do
    let cT ← boolTerm c.getNat
    let mut cases : Array Term := #[]
    for b in [0:16] do
      let bLit := Syntax.mkNumLit (toString b)
      elabCommand (← `(command| adder_case $a $bLit $c))
      cases := cases.push (← `($(name s!"case_{a.getNat}_{b}_{c.getNat}") n))
    let row := name s!"row_{a.getNat}_{c.getNat}"
    elabCommand (← `(command|
      theorem $row (b : ℕ) (hb : b < 16) (n : ℕ) : Sums $a b $cT n := by
        interval_cases b
        exacts [$cases,*]))
    elabCommand (← `(command| assert_standard_axioms $row))

/-- `flip_case a b c i`, with `c` written `0` or `1`: the run in which the lever number `i` is
used on the canonical level of `(a, b, c)`, followed by `checkpoints` until it is at rest, and
`flip_a_b_c_i : ∀ n, Flips a b c i n`. -/
elab "flip_case " a:num b:num c:num i:num : command =>
  inNamespace `Redstone.Exhaustive.FourBitAdder do
    let cT ← boolTerm c.getNat
    let k ← runNat (← `(settleTicks [.use (lever $i) .south] (settled $a $b $cT)))
    let tag := s!"{a.getNat}_{b.getNat}_{c.getNat}"
    let kLit := Syntax.mkNumLit (toString k)
    let start := name s!"start_{tag}"
    let sched := name s!"flipSchedule_{tag}_{i.getNat}"
    let run := name s!"flipRun_{tag}_{i.getNat}"
    let case := name s!"flip_{tag}_{i.getNat}"
    unless (← getEnv).contains ((← getCurrNamespace) ++ start.getId) do
      elabCommand (← `(command| def $start : Redstone.Level := settled $a $b $cT))
    elabCommand (← `(command|
      def $sched : Redstone.Schedule :=
        Redstone.Schedule.first [Redstone.Input.use (lever $i) Redstone.Direction.south] $kLit))
    elabCommand (← `(command| checkpoints $run := $sched from $start))
    elabCommand (← `(command|
      theorem $case (n : ℕ) : Flips $a $b $cT $i n :=
        flips_of_run (k := $kLit) (by decide) $(name s!"flipRun_{tag}_{i.getNat}_run")
          (by circuit_decide) n))
    elabCommand (← `(command| assert_standard_axioms $case))

/-- `flip_row a b c`: `flip_case a b c i` for the nine levers, and
`flips_a_b_c : ∀ i < 9, ∀ n, Flips a b c i n`. -/
elab "flip_row " a:num b:num c:num : command =>
  inNamespace `Redstone.Exhaustive.FourBitAdder do
    let cT ← boolTerm c.getNat
    let mut cases : Array Term := #[]
    for i in [0:9] do
      let iLit := Syntax.mkNumLit (toString i)
      elabCommand (← `(command| flip_case $a $b $c $iLit))
      cases := cases.push (← `($(name s!"flip_{a.getNat}_{b.getNat}_{c.getNat}_{i}") n))
    let row := name s!"flips_{a.getNat}_{b.getNat}_{c.getNat}"
    elabCommand (← `(command|
      theorem $row (i : ℕ) (hi : i < 9) (n : ℕ) : Flips $a $b $cT i n := by
        interval_cases i
        exacts [$cases,*]))
    elabCommand (← `(command| assert_standard_axioms $row))

/-- `flip_join a`: `flipsA_a : ∀ b < 16, ∀ c, ∀ i < 9, ∀ n, Flips a b c i n`, joined from the 32
theorems `flips_a_b_c` of `flip_row a b c` by case analysis on `b` and `c`. Each comes from the
file `FourBitAdder/Flip/A<a>B<b>C<c>.lean`; the command fails, naming the imports, unless all
of them are imported. -/
elab "flip_join " a:num : command =>
  inNamespace `Redstone.Exhaustive.FourBitAdder do
    let parts := (List.range 16).flatMap fun b => [0, 1].map fun c => (b, c)
    requireParts <| parts.map fun (b, c) =>
      (s!"flips_{a.getNat}_{b}_{c}",
        s!"RedstoneProps.FourBitAdderAddsAllInputs.Flip.A{pad a.getNat 2}B{pad b 2}C{c}")
    let (b, hb, c, i, hi, n) := (name "b", name "hb", name "c", name "i", name "hi", name "n")
    let cases : Array Term ← parts.toArray.mapM fun (b', c') =>
      `($(name s!"flips_{a.getNat}_{b'}_{c'}") $i $hi $n)
    let join := name s!"flipsA_{a.getNat}"
    elabCommand (← `(command|
      theorem $join ($b : ℕ) ($hb : $b < 16) ($c : Bool) ($i : ℕ) ($hi : $i < 9) ($n : ℕ) :
          Flips $a $b $c $i $n := by
        interval_cases $b <;> cases $c:ident
        exacts [$cases,*]))
    elabCommand (← `(command| assert_standard_axioms $join))

end Redstone.Exhaustive.FourBitAdder
