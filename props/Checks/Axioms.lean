import Lean
import RedstoneProps

/-!
# The axioms of the propositions

Every declaration of the library `RedstoneProps` may use the three axioms of Lean's foundations,
`propext`, `Classical.choice` and `Quot.sound`, and nothing else; in particular no
`Lean.ofReduceBool` (`native_decide`) and no axiom of its own. The two open problems are stated
with their proofs missing, so they, and only they, also use `sorryAx`. A placeholder such as
`vanilla := sorry` would make every statement about it depend on `sorryAx` and say nothing.

Lean warns about a declaration that writes `sorry` itself, but does not fail, does not follow the
dependencies of a declaration, and says nothing about other axioms; Lake has no axiom policy. So
`#check_axioms` does it, when `lake test` builds this library: it collects the axioms of every
declaration of the modules `RedstoneProps.*` (`Lean.collectAxioms`, what `#print axioms`
prints) and fails on any other. So that no module escapes, it first checks that every file of
`RedstoneProps/` is imported by `RedstoneProps.lean`, which this module imports.
-/

namespace Checks.Axioms

open Lean Elab Command

/-- The axioms of Lean's foundations. -/
def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The declarations that may also depend on `sorryAx`: the open problems, whose proofs are
missing. -/
def openProblems : List Name :=
  [``Redstone.Problems.SemiSeamless3x3.smallest_noEntities,
    ``Redstone.Problems.SemiSeamless3x3.fastest_noEntities]

/-- The modules of the `.lean` files under `dir`, a directory of modules named `root.*`. -/
partial def modulesUnder (dir : System.FilePath) (root : Name) : IO (Array Name) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← modulesUnder e.path (root.str e.fileName))
    else if e.path.extension == some "lean" then
      if let some stem := e.path.fileStem then out := out.push (root.str stem)
  return out

/-- Fails if a module of `RedstoneProps/` is not imported, or a declaration of `RedstoneProps.*`
uses an axiom it may not. -/
elab "#check_axioms" : command => do
  let env ← getEnv
  -- `<package>/Checks/Axioms.lean`
  let some pkg := (System.FilePath.mk (← getFileName)).parent.bind (·.parent)
    | throwError "cannot locate the package"
  let files ← (modulesUnder (pkg / "RedstoneProps") `RedstoneProps : IO _)
  let missing := files.filter (!env.header.moduleNames.contains ·)
  unless missing.isEmpty do
    throwError "these modules are not imported by `RedstoneProps.lean`: {missing}"
  let mut checked : Nat := 0
  let mut offenders : Array (Name × Name) := #[]
  let mut users : Array Name := #[]
  let mut axioms : Std.HashSet Name := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`RedstoneProps).isPrefixOf mod do continue
    for n in env.header.moduleData[i]!.constNames do
      checked := checked + 1
      for a in ← collectAxioms n do
        axioms := axioms.insert a
        if a == ``sorryAx then
          users := users.push n
          unless openProblems.contains n do offenders := offenders.push (n, a)
        else unless standard.contains a do offenders := offenders.push (n, a)
  if !offenders.isEmpty then
    throwError "declarations that use an axiom they may not: {offenders}"
  logInfo m!"{toString files.size} modules and {toString checked} declarations of RedstoneProps \
    checked. Axioms used: {axioms.toList.map (·.toString) |>.toArray.qsort (· < ·)}. \
    Depending on `sorryAx`: {users} (the open problems)."

#check_axioms

end Checks.Axioms
