import Lean

/-!
# The axioms of every declaration of the library

`assert_standard_axioms t` checks one theorem, where it is written. This script checks all of
them at once, together with everything else the library declares: helper theorems that are not
followed by `assert_standard_axioms`, lemmas, definitions whose type is a proposition, and the
definitions of the model itself. It fails unless every one of them depends on nothing but
`propext`, `Classical.choice` and `Quot.sound`, and lists those that depend on more.

```
lake build                                   # the script reads the build output
lake env lean --run tools/AxiomAudit.lean    # every module of the `Redstone` library
lake env lean --run tools/AxiomAudit.lean Redstone RedstoneExhaustive
lake env lean --run tools/AxiomAudit.lean +Redstone Redstone.Theorems.Basics.LeverLamp
```

An argument that names a `lean_lib` of `lakefile.toml` stands for the modules of its `globs`
(`Redstone`, `Redstone.Proof.+`, …), so a new proof file is audited as soon as the library
builds it; any other argument is the name of one module, and `+M` is always the module `M` (as
for `lake build`). Without arguments the library `Redstone` is audited. The CI runs the script
in each group of proof files, on `+Redstone` and the modules of the group, so that it reads
only what that job built.

## What is audited, and how

All the modules are imported, with every proof body (`OLeanLevel.private`). Two modules that
no module imports together may declare the same name with different types
(`Redstone.Lemmas.Torch` and `Redstone.Lemmas.TorchBurnout` do), and then cannot be imported
together: the script reads the
import graph and the names from the `.olean` files first, reports such names, and imports the
modules in as few batches as keep them apart, each declaration being audited once in the first
batch that has it. A declaration is
audited when the module that declares it has the same first component as one of the modules
asked for (`Redstone.…`): the model, the proof foundation, the lemmas, the theorems and the
contraptions, and also what the elaborator declared on the way (auxiliary lemmas, equation
lemmas, `match` functions). Mathlib and Lean are not audited for themselves, but whatever of
them a declaration of the library uses is part of its closure.

The closure is computed as `Lean.CollectAxioms.collect` computes it (the walk behind
`#print axioms` and `assert_standard_axioms`; `collect` below is a copy, since Lean does not
export it): the type and the value of definitions and theorems, the type of constructors and
recursors, and the constructors of an inductive type. Unlike `Lean.collectAxioms` it is not
given the axioms recorded for each imported module when it was compiled (`exportedAxiomsExt`):
every body is walked again here, down to the axioms themselves. One cache is shared by all
declarations, so each constant is walked once.

An axiom that the library declares itself is in its own closure and is reported like any
other. Compiled code that `implemented_by` or `extern` puts in place of a definition is not an
axiom and is never seen by the kernel. A proof that trusts compiled code instead of the kernel
depends on an axiom, and is reported: in this version of Lean, `decide` with compiled
evaluation declares one next to the theorem (`t._native.decide.ax_1_1`), which neither the word
check of the CI nor its check for lines that start with `axiom` can see; the older form depends
on an axiom of the namespace `Lean`. A proof that is not finished depends on `sorryAx`.

A module that declares a theorem by compiled evaluation, one that uses it, a definition of a
proposition that uses it and an unfinished theorem were audited once by hand (2026-12-01): all
four were reported, with the generated axioms themselves, and the script failed.
-/

open Lean

namespace AxiomAudit

/-- The axioms every declaration of the library may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The strings between double quotes on a line. -/
def quoted (line : String) : List String :=
  (line.splitOn "\"").zipIdx.filterMap fun (s, i) => if i % 2 == 1 then some s else none

/-- The `globs` of the `[[lean_lib]]` called `lib` in the text of `lakefile.toml`, if there is
such a library. A library without `globs` is its root module. -/
def libGlobs (toml : String) (lib : String) : Option (List String) := Id.run do
  let mut table := ""
  let mut found := false
  let mut globs : Option (List String) := none
  for raw in toml.splitOn "\n" do
    let line := (raw.splitOn "#").headD "" |>.trimAscii.toString
    if line.startsWith "[" then
      if found then break
      table := line
    else if table == "[[lean_lib]]" && line.startsWith "name" && quoted line == [lib] then
      found := true
    else if found && line.startsWith "globs" then
      -- the globs are read from this line only
      if !line.endsWith "]" then return none
      globs := some (quoted line)
  if found then some (globs.getD [lib]) else none

/-- The module names of the `.lean` files under `dir`, a directory of the package whose module
prefix is `pre`. -/
def modulesUnder (dir : System.FilePath) (pre : Name) : IO (Array Name) := do
  if !(← dir.isDir) then return #[]
  let files ← dir.walkDir
  let mut mods := #[]
  for f in files do
    if f.extension == some "lean" then
      let rel := (f.withExtension "").toString.drop (dir.toString.length + 1) |>.toString
      mods := mods.push <| (rel.splitOn System.FilePath.pathSeparator.toString).foldl
        (fun n s => Name.str n s) pre
  return mods.qsort Name.lt

/-- The modules a glob of a `lean_lib` stands for: `A.B` is the module itself, `A.B.+` every
module below it, `A.B.*` both. -/
def expandGlob (glob : String) : IO (Array Name) := do
  let file (n : Name) : System.FilePath := System.mkFilePath (n.components.map toString)
  if glob.endsWith ".+" then
    let n := (glob.dropEnd 2).toString.toName
    modulesUnder (file n) n
  else if glob.endsWith ".*" then
    let n := (glob.dropEnd 2).toString.toName
    return #[n] ++ (← modulesUnder (file n) n)
  else
    return #[glob.toName]

/-- The audit of one declaration: its name, the module that declares it, its kind, and the
axioms in its closure that are not standard. -/
structure Finding where
  name : Name
  module : Name
  kind : String
  extra : Array Name

/-- The state of the walk: the axioms of every constant walked so far, and those met since the
walk of the current constant began. -/
structure State where
  seen : NameMap (Array Name) := {}
  axioms : NameSet := {}

/-- `Lean.CollectAxioms.collect` without the recorded axioms of imported modules: adds the
axioms of `c` to `axioms`, and records them in `seen`. A constant met again while it is being
walked (an inductive type through its constructors) counts as having none, as in Lean; unlike
Lean, the constructors of an inductive type are then given the axioms of the type, so a theorem
that uses one constructor depends on what any constructor of its type depends on. -/
partial def collect (env : Environment) (c : Name) : StateM State Unit := do
  let s ← get
  if let some axs := s.seen.find? c then
    modify fun s => { s with axioms := axs.foldl (·.insert ·) s.axioms }
    return
  let saved := s.axioms
  modify fun s => { s with axioms := {}, seen := s.seen.insert c #[] }
  let collectExpr (e : Expr) : StateM State Unit := e.getUsedConstants.forM (collect env)
  match env.find? c with
  | some (.axiomInfo v) =>
    modify fun s => { s with axioms := s.axioms.insert c }
    collectExpr v.type
  | some (.defnInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => collectExpr v.type
  | some (.recInfo v) => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM (collect env)
  | none => pure ()
  let result := (← get).axioms.toArray.qsort Name.lt
  modify fun s => { s with
    seen := s.seen.insert c result
    axioms := result.foldl (·.insert ·) saved }
  -- A constructor walked while its type was being walked saw the type as having no axiom; it
  -- gets the axioms of the type, and so of all its constructors, now.
  if let some (.inductInfo v) := env.find? c then
    for ctor in v.ctors do
      modify fun s =>
        let own := (s.seen.find? ctor).getD #[]
        let all := result.foldl (·.insert ·) (own.foldl (·.insert ·) ({} : NameSet))
        { s with seen := s.seen.insert ctor (all.toArray.qsort Name.lt) }

/-- What kind of declaration a constant is, in words. -/
def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"


/-- What the `.olean` files say about one module of the library: what it imports and what it
declares, at every level (`.private` too, for a module of the module system). -/
structure ModuleInfo where
  imports : Array Name
  /-- The declared names, each with the hash of its type. -/
  names : Array (Name × UInt64)
  deriving Inhabited

/-- Reads the import graph and the declared names of `mods` and of every module of the library
(first component in `roots`) that they import, without importing anything. -/
partial def scan (roots : Array Name) (mods : Array Name) :
    StateT (Std.HashMap Name ModuleInfo) IO Unit := do
  for m in mods do
    if (← get).contains m || !roots.contains m.getRoot then continue
    let file ← findOLean m
    let (main, _) ← readModuleData file
    let named (d : ModuleData) := d.constants.map fun c => (c.name, c.type.hash)
    let mut names := named main
    if main.isModule then
      -- the parts point into each other, and are read together, in this order
      let parts ← readModuleDataParts #[file, file.addExtension "server",
        file.addExtension "private"]
      names := parts.foldl (fun ns (d, _) => ns ++ named d) #[]
    let imports := main.imports.map (·.module)
    modify (·.insert m { imports, names })
    scan roots imports

/-- The modules of the library that `m` imports, `m` included. -/
partial def closure (info : Std.HashMap Name ModuleInfo) (m : Name) (acc : NameSet := {}) :
    NameSet := Id.run do
  if acc.contains m || !info.contains m then return acc
  let mut acc := acc.insert m
  for i in info[m]!.imports do
    acc := closure info i acc
  return acc

/-- Audits every declaration of the modules of the library (first component in `roots`) that
`env` contains, with the cache `seen` of earlier batches. -/
def auditEnv (env : Environment) (roots : Array Name) (seen : Std.HashSet (Name × Name)) :
    Array Finding := Id.run do
  let decls := env.constants.fold (init := #[]) fun acc n ci =>
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if roots.contains m.getRoot && !seen.contains (n, m) then acc.push (n, m, ci) else acc
    | none => acc
  let decls := decls.qsort fun a b => Name.lt a.1 b.1
  -- One walk for all of them: `seen` is shared.
  (·.1) <| Id.run <| StateT.run (s := {}) do
    decls.mapM fun (n, m, ci) => do
      collect env n
      let axs := ((← get).seen.find? n).getD #[]
      return { name := n, module := m, kind := kindOf ci,
               extra := axs.filter (!standardAxioms.contains ·) }

end AxiomAudit

open AxiomAudit in
def main (args : List String) : IO UInt32 := do
  let start ← IO.monoMsNow
  let toml ← IO.FS.readFile "lakefile.toml"
  let targets := if args.isEmpty then ["Redstone"] else args
  let mut modules : Array Name := #[]
  for t in targets do
    if t.startsWith "+" then
      modules := modules.push (t.drop 1).toString.toName
    else match libGlobs toml t with
    | some globs =>
      for g in globs do
        modules := modules ++ (← expandGlob g)
    | none =>
      if toml.contains s!"name = \"{t}\"" then
        IO.println s!"axiom audit: cannot read the globs of `{t}` in lakefile.toml (one line, \
          `globs = [...]`, is expected)"
        return 1
      modules := modules.push t.toName
  if modules.isEmpty then
    IO.println "axiom audit: no module to audit"
    return 1
  let roots := modules.map (·.getRoot)
  initSearchPath (← findSysroot)
  -- Two modules of the library may declare the same name, if no module imports both; then
  -- they cannot be imported together. The modules are imported in batches that can.
  let info := (← (scan roots modules).run {}).2
  -- The same declaration made again (an equation lemma that two modules generate for a
  -- definition both use) is no clash, as for Lean: the type has to differ.
  let mut declarer : Std.HashMap Name (Name × UInt64) := {}
  let mut clashes : Array (Name × Name × Name) := #[]
  for (m, i) in info.toArray.qsort (fun a b => Name.lt a.1 b.1) do
    for (n, h) in i.names do
      match declarer[n]? with
      | some (m', h') =>
        if h != h' && !clashes.contains (n, m', m) then clashes := clashes.push (n, m', m)
      | none => declarer := declarer.insert n (m, h)
  for (n, a, b) in clashes do
    IO.println s!"axiom audit: {n} is declared both in {a} and in {b}"
  let clash (x y : NameSet) : Bool := clashes.any fun (_, a, b) =>
    (x.contains a && y.contains b) || (x.contains b && y.contains a)
  let mut batches : Array (Array Name × NameSet) := #[]
  for m in modules do
    let c := closure info m
    match batches.findIdx? (fun (_, bc) => !clash bc c) with
    | some k =>
      let (ms, bc) := batches[k]!
      batches := batches.set! k (ms.push m, c.foldl (·.insert ·) bc)
    | none => batches := batches.push (#[m], c)
  IO.println s!"axiom audit: {modules.size} modules of {targets}, imported in \
    {batches.size} batches"
  let mut findings : Array Finding := #[]
  let mut audited : Std.HashSet (Name × Name) := {}
  let mut importTime := 0
  for (ms, _) in batches do
    let t0 ← IO.monoMsNow
    let env ← importModules (ms.map ({ module := · })) {} (leakEnv := true)
    importTime := importTime + ((← IO.monoMsNow) - t0)
    let fs := auditEnv env roots audited
    findings := findings ++ fs
    audited := fs.foldl (fun s f => s.insert (f.name, f.module)) audited
  let done ← IO.monoMsNow
  let count (k : String) := (findings.filter (·.kind == k)).size
  IO.println s!"axiom audit: {findings.size} declarations of {info.size} modules \
    ({count "theorem"} theorems, {count "definition"} definitions, \
    {count "inductive"} inductive types, {count "constructor"} constructors, \
    {count "recursor"} recursors, {count "opaque"} opaque constants, {count "axiom"} axioms); \
    import {importTime / 1000} s, in all {(done - start) / 1000} s"
  let bad := findings.filter (!·.extra.isEmpty)
  if count "theorem" == 0 then
    IO.println "axiom audit: no theorem found; is the library built?"
    return 1
  for f in bad do
    IO.println s!"{f.kind} {f.name} ({f.module}) depends on {f.extra.toList}"
  if bad.isEmpty then
    IO.println s!"axiom audit: every declaration depends on {standardAxioms} at most"
    return 0
  else
    IO.println s!"axiom audit: {bad.size} declarations depend on axioms other than \
      {standardAxioms}"
    return 1
