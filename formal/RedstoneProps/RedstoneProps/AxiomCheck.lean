import Lean
import RedstoneProps.SmallestSemiSeamless3x3Door
import RedstoneProps.FastestSemiSeamless3x3Door
import RedstoneProps.Spec.Core
import RedstoneProps.Spec.SemiSeamless3x3Speed

/-!
# No definition rests on `sorry`

The two open problems are stated with their proofs missing (`sorry`). Nothing else may depend on
`sorryAx`: not `core`, not a definition of the specification, not anything of the model it is
built from. A placeholder such as `vanilla := sorry` would make every statement about it depend
on `sorryAx` and say nothing.

`#check_sorry_free` collects the axioms of every declaration of the modules `RedstoneProps.*`
that this module imports (`Lean.collectAxioms`, what `#print axioms` prints), and fails, so
that `lake build RedstoneProps` fails, if any declaration but the two open problems depends on
`sorryAx`. It also lists the axioms that appear at all. A new module of definitions or
statements has to be imported here to be checked.
-/

namespace Redstone.AxiomCheck

open Lean Elab Command

/-- The declarations that may depend on `sorryAx`: the open problems, whose proofs are missing. -/
def openProblems : List Name :=
  [``Redstone.Problems.SemiSeamless3x3.smallest_noEntities,
    ``Redstone.Problems.SemiSeamless3x3.fastest_noEntities]

/-- Fails if a declaration of `RedstoneProps.*` other than `openProblems` depends on
`sorryAx`. -/
elab "#check_sorry_free" : command => do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut offenders : Array Name := #[]
  let mut users : Array Name := #[]
  let mut axioms : Std.HashSet Name := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`RedstoneProps).isPrefixOf mod do continue
    for n in env.header.moduleData[i]!.constNames do
      checked := checked + 1
      let axs ← collectAxioms n
      for a in axs do axioms := axioms.insert a
      if axs.contains ``sorryAx then
        users := users.push n
        unless openProblems.contains n do offenders := offenders.push n
  if !offenders.isEmpty then
    throwError "these declarations depend on `sorryAx` but are not open problems: {offenders}"
  logInfo m!"{toString checked} declarations of RedstoneProps checked. Axioms used: \
    {axioms.toList.map (·.toString) |>.toArray.qsort (· < ·)}. Depending on `sorryAx`: {users} \
    (the open problems)."

#check_sorry_free

end Redstone.AxiomCheck
