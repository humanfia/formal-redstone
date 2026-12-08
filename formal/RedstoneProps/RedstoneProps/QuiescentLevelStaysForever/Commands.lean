import Lean.Elab.BuiltinCommand

/-!
# What the commands of the exhaustive library share

The files of runs in the exhaustive entries of `formal/RedstoneProps` (the rows of the adder, the
rounds of the item sorter, the pulses of the dropper T flip-flop, the periods of Etho's hopper
clock) are one command each; the files that join them are one command and their imports. The
commands are defined next to the statements they prove (`FourBitAdder/Case.lean` and `Basic.lean` of
each container circuit). This file has what they share:

* how the runs are cut into files (`Pieces`): the item sorter (`sorterRounds`), the dropper
  T flip-flop (`tffPulses`) and the hopper clock with one, two and three items
  (`hopperClocks`). The command of a file of runs checks that its range is one of these, and
  the command that joins the files reads the ranges from here, so the two agree;
* `inNamespace`, which elaborates the declarations of a command in the namespace of their
  family, with `Elab.async` off;
* `requireParts`, with which a command that joins files checks that every part it joins is
  declared, and names the import that is missing if one is not;
* `joinProof`, the proof that joins the parts of a range by case analysis on the bounds;
* `ident`, `lit`, `pad`, `run`, `addDoc`, `tacticSeq`: names as written, number literals,
  numbers in file names, elaborating a command, docstrings of the declarations the commands
  make, and tactic sequences.

Nothing here is evaluated by the kernel or trusted by a theorem: the commands only write
declarations, which Lean checks as it checks every other.
-/

namespace Redstone.Exhaustive.Commands

open Lean Elab Command

/-- The identifier `s` as written, without macro scopes: the declarations the commands make
have exactly the names that the files written by hand use. -/
def ident (s : String) : Ident := mkIdent (Name.mkSimple s)

/-- The number literal `n`. -/
def lit (n : Nat) : NumLit := Syntax.mkNumLit (toString n)

/-- `n` in decimal, with zeros in front up to `width` digits, as in the names of the files. -/
def pad (n width : Nat) : String :=
  let s := toString n
  "".pushn '0' (width - s.length) ++ s

/-- Elaborates `cmd`. -/
def run (cmd : TSyntax `command) : CommandElabM Unit := elabCommand cmd

/-- Gives the declaration `s` of the current namespace the docstring `doc`. -/
def addDoc (s : String) (doc : String) : CommandElabM Unit := do
  addDocStringCore ((← getCurrNamespace) ++ Name.mkSimple s) doc

/-- Runs `k` in the namespace `ns` with `Elab.async` off, as the files of runs did with
`set_option Elab.async false` and `namespace ns`. The option is turned off in the scope the
command is used in and stays off after it, so that what the frontend does after the command
(the linters) is not run in the background either. The command is used outside any namespace
(the files of runs have none) or in `ns` itself; `checkpoints` names its declarations after the
current namespace, so the namespace is really entered. -/
def inNamespace (ns : Name) (k : CommandElabM Unit) : CommandElabM Unit := do
  modifyScope fun sc => { sc with opts := Elab.async.set sc.opts false }
  -- `withScope id` gives back the scopes as they were if `k` fails inside the namespace.
  withScope id do
    let curr ← getCurrNamespace
    if curr == ns then
      k
    else if curr.isAnonymous then
      withNamespace ns k
    else
      throwError "this command declares in `{ns}`: use it outside any namespace or in `{ns}`, \
        not in `{curr}`"

/-- How a run is cut into files: the numbers `first` to `last` (both included), `step` per
file. -/
structure Pieces where
  /-- The first number. -/
  first : Nat
  /-- The last number. -/
  last : Nat
  /-- How many numbers one file holds. -/
  step : Nat

/-- The ranges `[a, b)` of the files, in order: `a` is `first`, `first + step`, ..., and the
last range ends at `last + 1`. -/
def Pieces.ranges (p : Pieces) : List (Nat × Nat) :=
  go (p.last + 1 - p.first) p.first
where
  /-- The ranges from `a` on; `fuel` bounds the number of ranges. -/
  go : Nat → Nat → List (Nat × Nat)
    | 0, _ => []
    | fuel + 1, a =>
      if p.step = 0 ∨ p.last < a then []
      else (a, min (a + p.step) (p.last + 1)) :: go fuel (a + p.step)

/-- Fails unless `[a, b)` is one of the ranges of `p`. -/
def Pieces.check (p : Pieces) (what : String) (a b : Nat) : CommandElabM Unit :=
  unless p.ranges.contains (a, b) do
    throwError "[{a}, {b}) is not one of the ranges of {what}: they are [a, a + {p.step}) for \
      a = {p.first}, {p.first + p.step}, ..., the last one cut at {p.last + 1}"

/-- The item sorter: the rounds from `canon n` for `1 ≤ n ≤ 1728`, 16 per file. The chest of
the sorting cell takes `27 * 64 = 1728` items; the round from `canon 1728` ends with the chest
full (`canon 1729`). The round from `canon 0` is `ItemSorter/First.lean`. -/
def sorterRounds : Pieces := { first := 1, last := 1728, step := 16 }

/-- The dropper T flip-flop: the pulses from `canon j` for `j < 2048`, 24 per file. -/
def tffPulses : Pieces := { first := 0, last := 2047, step := 24 }

/-- What is checked of Etho's hopper clock with `items` items. -/
structure ClockRun where
  /-- The number of items in the clock. -/
  items : Nat
  /-- The game ticks of one period (`sched<items>` in `HopperClock/Basic.lean`). -/
  period : Nat
  /-- The number of periods checked. -/
  checked : Nat
  /-- How many periods one file holds. -/
  step : Nat

/-- The periods `j < checked`, `step` per file. -/
def ClockRun.pieces (c : ClockRun) : Pieces := { first := 0, last := c.checked - 1, step := c.step }

/-- Etho's hopper clock with one, two and three items. -/
def hopperClocks : List ClockRun :=
  [{ items := 1, period := 14, checked := 720, step := 30 },
   { items := 2, period := 20, checked := 500, step := 20 },
   { items := 3, period := 36, checked := 280, step := 12 }]

/-- The clock with `k` items, or an error. -/
def hopperClock (k : Nat) : CommandElabM ClockRun :=
  match hopperClocks.find? (·.items == k) with
  | some c => pure c
  | none => throwError "no hopper clock with {k} items is checked: \
      {hopperClocks.map (·.items)}"

/-- Fails unless every part that a command joins is declared in the current namespace. A part
is the name of a declaration and the module that declares it; the error names every part that
is missing and the import that brings it. -/
def requireParts (parts : List (String × String)) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let env ← getEnv
  let missing := parts.filter fun (s, _) => !env.contains (ns ++ Name.mkSimple s)
  unless missing.isEmpty do
    throwError "{missing.length} of the parts to join are not declared; the file needs:\
      {String.join (missing.map fun (s, m) => s!"\n  import {m}  -- declares `{s}`")}"

/-- A tactic sequence of the tactics `tacs`. -/
def tacticSeq (tacs : Array (TSyntax `tactic)) :
    CommandElabM (TSyntax ``Lean.Parser.Tactic.tacticSeq) :=
  `(Lean.Parser.Tactic.tacticSeq| $tacs*)

/-- The tactics that prove `P v` by splitting at the bounds of the ranges `rs`, in order, with
the hypothesis `hhi : v < b` for the end `b` of the last range. For the range `[a, b)` they
use `part a v (_ : a ≤ v) (_ : v < b)`; `lo` proves `a ≤ v` for the first range. -/
def joinProof (v : Ident) (rs : List (Nat × Nat)) (part : Nat → Ident) (lo : Term) :
    CommandElabM (Array (TSyntax `tactic)) := do
  let hhi := ident "hhi"
  let mut tacs : Array (TSyntax `tactic) := #[]
  let mut k := 0
  for (a, b) in rs do
    let lo' : Term ← if k = 0 then pure lo else `(hlo)
    if k + 1 < rs.length then
      tacs := tacs.push (← `(tactic| rcases Nat.lt_or_ge $v $(lit b) with h | h))
      tacs := tacs.push (← `(tactic| · exact $(part a) $v $lo' h))
      tacs := tacs.push (← `(tactic| have hlo : $(lit b) ≤ $v := h))
    else
      tacs := tacs.push (← `(tactic| exact $(part a) $v $lo' $hhi))
    k := k + 1
  return tacs

end Redstone.Exhaustive.Commands
