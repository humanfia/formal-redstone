import RedstoneProps.ButtonGivesFixedLengthPulse.Trace

/-!
# Writing out a range of game ticks

The theorems that state an observation after every game tick of a run are stated with
`Redstone.Theorems.Pulse.after` over `List.range' a n` (the game ticks `a` to `a + n - 1`).
To prove them the range has to be a list written out, so that each entry can be rewritten to
its checkpoint. `unfold_ticks a n` does that: it rewrites `List.range' a n` in the goal into
`[a, a + 1, ..., a + n - 1]`, each a numeral. For a short range one writes the list by hand;
this is for the long ones (`FullStack.lean` has 520 game ticks).
-/

namespace Redstone.Theorems

open Lean Elab Tactic in
/-- `unfold_ticks a n` rewrites `List.range' a n` into the list of its `n` numerals. The
equation is checked by the kernel. -/
elab "unfold_ticks " a:num n:num : tactic => do
  let elems : Array (TSyntax `term) :=
    (Array.range n.getNat).map fun i => ⟨(Syntax.mkNumLit (toString (a.getNat + i))).raw⟩
  let lst ← `([$elems,*])
  evalTactic (← `(tactic| rw [show List.range' $a $n = $lst from by decide +kernel]))

end Redstone.Theorems
