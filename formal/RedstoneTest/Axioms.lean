import Lean
import RedstoneCore
import RedstoneSpecs
import RedstoneTheorems

/-!
# The axioms and the imports of the libraries

Every declaration of the libraries `RedstoneCore`, `RedstoneSpecs` and `RedstoneTheorems` may use
the three axioms of Lean's foundations, `propext`, `Classical.choice` and `Quot.sound`, and nothing
else; in particular no `Lean.ofReduceBool` (`native_decide`) and no axiom of its own. The two open
problems are stated with their proofs missing, so they, and only they, also use `sorryAx`. A
placeholder such as `vanilla := sorry` would make every statement about it depend on `sorryAx`
and say nothing.

Lean warns about a declaration that writes `sorry` itself, but does not fail, does not follow the
dependencies of a declaration, and says nothing about other axioms; Lake has no axiom policy, and
does not restrict which library imports which. So `#check_libraries` does it, when `lake test`
builds this library:

* **Every module is in its root.** Every file under `RedstoneCore/`, `RedstoneSpecs/` and
  `RedstoneTheorems/` is imported by `RedstoneCore.lean`, `RedstoneSpecs.lean` and
  `RedstoneTheorems.lean`, which this module imports, so that no module escapes the checks below.
* **The imports go one way.** `RedstoneTheorems → RedstoneSpecs → RedstoneCore`: a module of
  `RedstoneCore` imports only Lean (`Init`, `Std`, `Lean`) and `RedstoneCore`, in particular
  not Mathlib; a module of `RedstoneSpecs` imports no module of `RedstoneTheorems`; none of the
  three imports `RedstoneTest`. Checking the direct imports of every module suffices: nothing
  outside these libraries imports them.
* **The axioms.** The axioms of every declaration of the three libraries (`Lean.collectAxioms`,
  what `#print axioms` prints).
-/

namespace RedstoneTest.Axioms

open Lean Elab Command

/-- The libraries checked here, lowest first. -/
def libraries : List Name := [`RedstoneCore, `RedstoneSpecs, `RedstoneTheorems]

/-- The axioms of Lean's foundations. -/
def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The declarations that may also depend on `sorryAx`: the open problems, whose proofs are
missing. -/
def openProblems : List Name :=
  [``Redstone.Problems.SemiSeamless3x3.smallest_noEntities,
    ``Redstone.Problems.SemiSeamless3x3.fastest_noEntities]

/-- The library of a module: the first component of its name. -/
def rootOf (mod : Name) : Name := mod.getRoot

/-- May a module of the library `lib` import the module `imp`? -/
def mayImport (lib imp : Name) : Bool :=
  let r := rootOf imp
  if lib == `RedstoneCore then [`Init, `Std, `Lean, `RedstoneCore].contains r
  else if lib == `RedstoneSpecs then !([`RedstoneTheorems, `RedstoneTest].contains r)
  else r != `RedstoneTest

/-- The modules of the `.lean` files under `dir`, a directory of modules named `root.*`. -/
partial def modulesUnder (dir : System.FilePath) (root : Name) : IO (Array Name) := do
  let mut out := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then
      out := out ++ (← modulesUnder e.path (root.str e.fileName))
    else if e.path.extension == some "lean" then
      if let some stem := e.path.fileStem then out := out.push (root.str stem)
  return out

/-- Fails if a module of the three libraries is not imported by its root, imports against the
direction of the libraries, or has a declaration that uses an axiom it may not. -/
elab "#check_libraries" : command => do
  let env ← getEnv
  -- `<package>/RedstoneTest/Axioms.lean`
  let some pkg := (System.FilePath.mk (← getFileName)).parent.bind (·.parent)
    | throwError "cannot locate the package"
  let mut files : Array Name := #[]
  for lib in libraries do
    files := files ++ (← (modulesUnder (pkg / lib.toString) lib : IO _))
  let missing := files.filter (!env.header.moduleNames.contains ·)
  unless missing.isEmpty do
    throwError "these modules are not imported by the root module of their library: {missing}"
  let mut checked : Nat := 0
  let mut modules : Nat := 0
  let mut wrongImports : Array (Name × Name) := #[]
  let mut offenders : Array (Name × Name) := #[]
  let mut users : Array Name := #[]
  let mut axioms : Std.HashSet Name := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    let lib := rootOf mod
    unless libraries.contains lib do continue
    modules := modules + 1
    for imp in env.header.moduleData[i]!.imports do
      unless mayImport lib imp.module do wrongImports := wrongImports.push (mod, imp.module)
    for n in env.header.moduleData[i]!.constNames do
      checked := checked + 1
      for a in ← collectAxioms n do
        axioms := axioms.insert a
        if a == ``sorryAx then
          users := users.push n
          unless openProblems.contains n do offenders := offenders.push (n, a)
        else unless standard.contains a do offenders := offenders.push (n, a)
  if !wrongImports.isEmpty then
    throwError "modules that import against `RedstoneTheorems → RedstoneSpecs → RedstoneCore`: \
      {wrongImports}"
  if !offenders.isEmpty then
    throwError "declarations that use an axiom they may not: {offenders}"
  logInfo m!"{toString modules} modules and {toString checked} declarations of \
    {libraries} checked. Axioms used: \
    {axioms.toList.map (·.toString) |>.toArray.qsort (· < ·)}. \
    Depending on `sorryAx`: {users} (the open problems)."

#check_libraries

end RedstoneTest.Axioms
