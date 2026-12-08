import Lean

/-!
# The axioms of every declaration of the library

`assert_standard_axioms t` checks one theorem, where it is written. This script checks all of
them at once, together with everything else the library declares: helper theorems that are not
followed by `assert_standard_axioms`, lemmas, definitions whose type is a proposition, and the
definitions of the model itself. A finished declaration depends on nothing but `propext`,
`Classical.choice` and `Quot.sound`.

A declaration that depends on `sorryAx` as well, and on no other axiom, is *unfinished*: a
proof is missing, in it or in something it uses. A statement that is not proved yet may be
written as a theorem whose proof is missing, so the script lists the unfinished declarations
and their number and does not fail because of them. It fails when a declaration depends on
any other axiom, with or without `sorryAx`, and lists those declarations with their axioms.

```
lake build                                   # the script reads the build output
lake env lean --run tools/AxiomAudit.lean    # every module of the `Redstone` library
lake env lean --run tools/AxiomAudit.lean Redstone RedstoneExhaustive
lake env lean --run tools/AxiomAudit.lean +Redstone Redstone.Props.Theorems.Basics.LeverLamp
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
`#print axioms` and `assert_standard_axioms`; `collect` below walks the same graph, since Lean
does not export it): the type and the value of definitions and theorems, the type of
constructors and recursors, and the constructors of an inductive type. Unlike
`Lean.collectAxioms` it is not given the axioms recorded for each imported module when it was
compiled (`exportedAxiomsExt`): every body is walked again here, down to the axioms
themselves. One cache is shared by all declarations, so each constant is walked once.
Constants that depend on each other (an inductive type and its constructors, the types of a
mutual block) get the same closure; the doc comment of `collect` says how.

An axiom that the library declares itself is in its own closure and is reported like any
other. Compiled code that `implemented_by` or `extern` puts in place of a definition is not
an axiom and is never seen by the kernel. A proof that trusts compiled code instead of the kernel
depends on an axiom, and is reported: in this version of Lean, `decide` with compiled
evaluation declares one next to the theorem (`t._native.decide.ax_1_1`), which neither the word
check of the CI nor its check for the keyword that declares one can see; the older form depends
on an axiom of the namespace `Lean`.

The audit reads what was built, and an axiom is all it can see. A declaration that Lean was
told to add without the check of its kernel has none: a false theorem then depends on nothing
and passes the audit. Lean has an option for this and functions behind it. The word check of
the CI (`tools/check_words.py`, which names them) rejects them in every tracked file that can
configure or call Lean, this one included.

A module that declares a theorem by compiled evaluation, one that uses it and a definition of
a proposition that uses it were audited once by hand (2026-12-01): all three were reported,
with the generated axioms themselves, and the script failed.

## Unfinished declarations

Lean puts the axiom `sorryAx` in place of a missing proof, so a declaration that uses an
unfinished one depends on `sorryAx` too. The list says which is which. "A proof is missing"
stands after a declaration whose own type or value names `sorryAx`; "uses" and the names of
such declarations (five at most) after one that only depends on them.

The elaborator sometimes makes further declarations for the one that was written: for a
definition `d` by well-founded recursion the function of one argument behind it (`d._unary`)
and its equation theorems (`d.eq_def`, `d.eq_1`). A proof that is missing in `d` may be stored
in the first and shows in the others. They are counted with `d`: where they name `sorryAx`, a
proof of `d` is missing, and they come after the list, each with the declaration it was made
for (in the job summary only their number is given). This is done for the equation theorems
of a definition, whose names Lean reserves, and for the names of `isPartName` below, and only
when `d` is listed or reported itself. Every other declaration that the elaborator makes is
listed like a written one: the function that the definitions of a mutual block share
(`d._mutual`, named after the first of them), what Lean derives from an inductive type.

In the list the declarations with a missing proof come first, then the theorems that use one,
then the other declarations that do.

When the environment variable `GITHUB_STEP_SUMMARY` names a file, as in a job of GitHub
Actions, the list is appended to it in Markdown.

A module of unfinished declarations was audited by hand (2026-12-06). It had theorems and
definitions with a missing proof (a tactic proof, one case of a `match`, a field of a
structure, proofs of termination, one of them in a mutual block of definitions), a private
one, theorems and an instance that use them, two mutual inductive types of which one
constructor names an unfinished definition, with a theorem about each type, two definitions
marked `unsafe` that call each other, a proved theorem and a finished definition. The 12 with
a missing proof and the 67 that use one (the theorems, then the two types and what Lean
derives from them) were listed as such, the 9 declarations made for the definitions by
well-founded recursion came after them, the two finished ones were not listed, and the script
did not fail. With an axiom added to the module, a theorem that uses it, one that uses both
it and an unfinished theorem, and two more mutual inductive types that reach it, with a
theorem about the second type, all of these were reported with their axioms and the script
failed.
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

/-- The audit of one declaration: its name, the module that declares it, its kind, the axioms
in its closure that are not standard, the declarations in its closure that name `sorryAx`
themselves (`gaps`), and the declaration it was made for (`owner`). -/
structure Finding where
  name : Name
  module : Name
  kind : String
  extra : Array Name
  gaps : Array Name
  owner : Name

/-- Whether `s` is a name component that the elaborator writes for a part or a copy of the
declaration it follows: the function of one argument behind a definition by well-founded
recursion (`d._unary`), the copies of a definition that are unfolded and compiled
(`d._sunfold`, `d._unsafe_rec`), a proof or a `simp` lemma taken out of a term (`d._proof_1`,
`d._simp_2`). The names are those of this version of Lean. `d._mutual` is not one of them: the
definitions of a mutual block share it. -/
def isPartName (s : String) : Bool :=
  s == "_unary" || s == "_sunfold" || s == "_unsafe_rec" ||
  ["_proof_", "_simp_"].any fun p =>
    s.startsWith p && (s.toList.drop p.length).all fun ch => ch.isDigit || ch == '_'

/-- The declaration that `c` was made for by the elaborator, or `c` itself. An equation theorem
of a definition (`d.eq_def`, `d.eq_1`, names that Lean reserves) was made for the definition,
and a name that ends in components for parts of a declaration (`isPartName`) for the name
without them, when that is a declaration. -/
def owner (env : Environment) (c : Name) : Name :=
  let rec strip : Name → Name
    | .str p s => if isPartName s then strip p else .str p s
    | n => n
  let d := match Meta.declFromEqLikeName env c with
    | some (d, _) => d
    | none => c
  let p := strip d
  if env.contains p then p else d

/-- What the walk knows of a constant it has met. -/
inductive Status where
  /-- Its walk has begun, as the `index`-th of all, and its closure is not walked yet. -/
  | pending (index : Nat)
  /-- Its closure is walked: the axioms and the gaps in it, in order. -/
  | done (axioms gaps : Array Name)

/-- The state of the walk. -/
structure State where
  seen : NameMap Status := {}
  /-- The number of walks begun so far. -/
  count : Nat := 0
  /-- The pending constants whose own walk is over, in the order the walks ended. -/
  waiting : Array Name := #[]
  /-- The axioms and the gaps met since the walk of the current constant began. -/
  axioms : NameSet := {}
  gaps : NameSet := {}
  /-- The least index of a pending constant met since the walk of the current constant began,
  its own included. -/
  low : Nat := 0

/-- The names of `a` and of `b`, in order. -/
def mergeNames (a b : Array Name) : Array Name :=
  (b.foldl (·.insert ·) (a.foldl (·.insert ·) ({} : NameSet))).toArray.qsort Name.lt

/-- `Lean.CollectAxioms.collect` without the recorded axioms of imported modules: adds the
axioms of `c` to `axioms`, and records them in `seen`.

The same walk collects the gaps: the constants of the closure of `c` whose own type or value
names `sorryAx`, the axiom Lean puts in place of a missing proof.

Constants may depend on each other: an inductive type and its constructors, the types of a
mutual block, definitions marked `unsafe` that call each other. Lean counts a constant met
again while it is being walked as having no axiom, which is right for the constant the walk
began with and wrong for the others when their results are kept, as they are here. So
constants that depend on each other are recorded together, with the same result, when the
walk of the first of them ends (they are a strongly connected component of the graph, found
as in Tarjan's algorithm): one that met a constant still being walked waits in `waiting`
until then. In particular the constructors of an inductive type depend on what the type
depends on. -/
partial def collect (env : Environment) (c : Name) : StateM State Unit := do
  let s ← get
  match s.seen.find? c with
  | some (.done axs gaps) =>
    modify fun s => { s with
      axioms := axs.foldl (·.insert ·) s.axioms
      gaps := gaps.foldl (·.insert ·) s.gaps }
    return
  | some (.pending i) =>
    modify fun s => { s with low := min s.low i }
    return
  | none => pure ()
  let (index, mark) := (s.count, s.waiting.size)
  let (savedAxioms, savedGaps, savedLow) := (s.axioms, s.gaps, s.low)
  modify fun s => { s with
    axioms := {}, gaps := {}, low := index, count := index + 1
    seen := s.seen.insert c (.pending index) }
  let collectExpr (e : Expr) : StateM State Unit := do
    let used := e.getUsedConstants
    if used.contains ``sorryAx then modify fun s => { s with gaps := s.gaps.insert c }
    used.forM (collect env)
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
  let s ← get
  let axs := s.axioms.toArray.qsort Name.lt
  let gaps := s.gaps.toArray.qsort Name.lt
  let low := s.low
  modify fun s =>
    let s := { s with
      axioms := axs.foldl (·.insert ·) savedAxioms
      gaps := gaps.foldl (·.insert ·) savedGaps }
    if low < index then
      -- `c` reaches a constant whose walk began before its own and that is not recorded yet,
      -- and that one reaches `c`: they depend on the same, which is known when the walk of
      -- the first of them ends.
      { s with waiting := s.waiting.push c, low := min savedLow low }
    else
      -- The walk saw all that `c` depends on. The constants that have waited since it began
      -- reach `c`, and `c` reaches them.
      let group := (s.waiting.extract mark s.waiting.size).push c
      { s with
        seen := group.foldl (·.insert · (.done axs gaps)) s.seen
        waiting := s.waiting.shrink mark
        low := savedLow }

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
      -- No other walk is going on, so that of `n` has recorded it; if it had not, the
      -- declaration would be reported, with this name in the place of an axiom.
      let (axs, gaps) := match (← get).seen.find? n with
        | some (.done axs gaps) => (axs, gaps)
        | _ => (#[`AxiomAudit.walkNotRecorded], #[])
      return { name := n, module := m, kind := kindOf ci,
               extra := axs.filter (!standardAxioms.contains ·), gaps, owner := owner env n }

/-- `n` things called `noun`, in words. -/
def plural (n : Nat) (noun : String) : String :=
  if n == 1 then s!"1 {noun}" else s!"{n} {noun}s"

/-- Appends `text` to the job summary of GitHub Actions, when the script runs in a job. -/
def appendSummary (text : String) : IO Unit := do
  let some path ← IO.getEnv "GITHUB_STEP_SUMMARY" | return
  if path.isEmpty then return
  try
    (← IO.FS.Handle.mk path .append).putStr text
  catch e =>
    IO.println s!"axiom audit: the job summary was not written: {e}"

/-- The most names one line of the list of unfinished declarations gives. -/
def namesLimit : Nat := 5

/-- The most unfinished declarations the job summary lists. -/
def summaryLimit : Nat := 200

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
  if count "theorem" == 0 then
    IO.println "axiom audit: no theorem found; is the library built?"
    return 1
  -- Unfinished: `sorryAx`, and no other axiom beyond the standard ones.
  let onlySorry (f : Finding) : Bool := f.extra == #[``sorryAx]
  let unfinished := findings.filter onlySorry
  let bad := findings.filter fun f => !f.extra.isEmpty && !onlySorry f
  -- A gap in a declaration that the elaborator made for another one is a gap of that one, when
  -- that one is reported too; the declaration made for it then comes after the list.
  let reported : NameSet :=
    findings.foldl (fun s f => if f.extra.isEmpty then s else s.insert f.name) {}
  let ownerOf : NameMap Name := findings.foldl (init := {}) fun m f =>
    if f.owner != f.name && reported.contains f.owner then m.insert f.name f.owner else m
  let home (g : Name) : Name := (ownerOf.find? g).getD g
  let (aux, listed) := unfinished.partition (ownerOf.contains ·.name)
  let (own, users) := listed.partition fun f => f.gaps.any (home · == f.name)
  -- theorems first: an unfinished definition is also used by all that Lean derives from it
  let users := (users.filter (·.kind == "theorem")) ++ users.filter (·.kind != "theorem")
  -- One line of the list; `quote` writes a name.
  let describe (quote : String → String) (f : Finding) : String :=
    let head := s!"{f.kind} {quote (toString f.name)} ({quote (toString f.module)})"
    let names := (mergeNames (f.gaps.map home) #[]).filter (· != f.name)
    let shown := (names.extract 0 namesLimit).toList.map fun n => quote (toString n)
    let more := if names.size > namesLimit then s!" and {names.size - namesLimit} more" else ""
    if f.gaps.any (home · == f.name) then s!"{head}: a proof is missing"
    else if names.isEmpty then s!"{head}: uses a missing proof"
    else s!"{head}: uses {", ".intercalate shown}{more}"
  unless unfinished.isEmpty do
    let counts := s!"{own.size} with a missing proof, {users.size} that use one"
    let auxiliary := if aux.isEmpty then "" else
      s!", and {plural aux.size "declaration"} that the elaborator made for them"
    IO.println s!"axiom audit: {plural listed.size "unfinished declaration"} ({counts})\
      {auxiliary}: they depend on sorryAx and on no other axiom beyond {standardAxioms}. \
      Listed, not an error"
    for f in own ++ users do
      IO.println (describe id f)
    for f in aux do
      IO.println s!"{f.kind} {f.name} ({f.module}): made by the elaborator for {home f.name}"
    let code (s : String) : String := "`" ++ s ++ "`"
    let items := ((own ++ users).extract 0 summaryLimit).toList.map fun f =>
      s!"- {describe code f}\n"
    let more := if listed.size > summaryLimit then
      s!"- and {listed.size - summaryLimit} more, in the log of the step\n" else ""
    appendSummary s!"### Unfinished declarations\n\nThe axiom audit of \
      {plural info.size "module"} found {plural listed.size "unfinished declaration"} \
      ({counts}){auxiliary}: they depend on `sorryAx` and on no other axiom beyond the \
      standard three. They are listed; they do not fail the audit.\n\n\
      {String.join items}{more}\n"
  for f in bad do
    IO.println s!"{f.kind} {f.name} ({f.module}) depends on {f.extra.toList}"
  if bad.isEmpty then
    let every := if unfinished.isEmpty then "every declaration" else "every other declaration"
    IO.println s!"axiom audit: {every} depends on {standardAxioms} at most"
    return 0
  else
    IO.println s!"axiom audit: {plural bad.size "declaration"} with axioms other than \
      {standardAxioms} and sorryAx"
    return 1
