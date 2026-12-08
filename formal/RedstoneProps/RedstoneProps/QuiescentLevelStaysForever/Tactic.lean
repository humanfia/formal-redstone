import Lean
import Redstone.Mechanics.Dispatch
import RedstoneProps.QuiescentLevelStaysForever.Axioms
import RedstoneProps.QuiescentLevelStaysForever.Checkpoint

/-!
# The tactic and the command that prove circuits

* `circuit_decide` closes a closed, decidable statement by letting the kernel evaluate it
  (`decide +kernel`). It refuses to run while Lean elaborates the theorems of the file on
  several threads, because kernel evaluations that run side by side are many times slower: a
  file that uses it has to say `set_option Elab.async false`.
* `lit% e` evaluates the closed term `e` with compiled code and gives its value back written
  out as a term.
* `checkpoints name := schedule from level` plays a schedule on a level with compiled code,
  defines the level after every game tick as a literal (`name_1`, `name_2`, ...), and proves,
  by kernel evaluation, that each game tick takes one literal to the next (`name_step_k`),
  that the first `k` ticks of the schedule end in `name_k` (`name_run_k`), and that the whole
  schedule ends in the last literal (`name_run`).
  The literals are written so that the kernel reads them cheaply: the blocks of a level are
  a constant of their own, a trie in constructors, shared by all the checkpoints with the
  same blocks (`Level.withWorlds`, `World.ofTree` in `Redstone.Proof.Checkpoint`).

* `check_literals α : xs` checks that every value of the list `xs : List α` survives being
  written out and read back by this machinery;
  `formal/RedstoneProps/RedstoneProps/EveryBlockLiteralReadsBack.lean` runs it on the default state
  of every block.

Nothing here is trusted. Compiled code only proposes the literals; every `name_step_k` is
checked by the kernel, and the command fails unless `name_run` depends on the three standard
axioms only. The command builds the proof terms of its step lemmas itself and hands them to
the kernel; an ill-formed term is a kernel error, not a wrong theorem.

Left out: levels with entities (`Level.beqBlocks` rejects them, and so does the command).
-/

namespace Redstone.Proof

open Lean Elab Meta Term Command Tactic

/-- The initial levels that have been written out by a `checkpoints` command: the name of the
level, of its literal and of the theorem that they are equal. A second run from the same level
starts from the literal, and does not build the level again. -/
initialize startLiteralExt :
    SimplePersistentEnvExtension (Name × Name × Name) (NameMap (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (a, b, c) => m.insert a (b, c)
    addImportedFn := fun ass =>
      ass.foldl (fun m as => as.foldl (fun m (a, b, c) => m.insert a (b, c)) m) {}
  }

/-- `circuit_decide` proves a closed decidable proposition by kernel evaluation
(`decide +kernel`). The file must set `set_option Elab.async false`, so that the evaluations of
a file run one after the other.

A level in the statement that a `checkpoints` command has written out (the level a run starts
from, `name_start`) is first replaced by its literal, by `name_start_eq`: the kernel then reads
the level instead of building it from its definition.

The `Decidable` instance of a long conjunction of observations, each an `Option` of a tuple
(`formal/RedstoneProps/RedstoneProps/QuiescentLevelStaysForever/Build.lean`), takes more instances
than the default bound of the instance search; `circuit_decide` raises that bound. -/
elab "circuit_decide" : tactic => do
  if Lean.Elab.async.get (← getOptions) then
    throwError "circuit_decide: put `set_option Elab.async false` at the top of this file. \
      Kernel evaluations that run side by side are many times slower \
      (formal/RedstoneProps/README.md, \"What it costs\")."
  let starts := startLiteralExt.getState (← getEnv)
  unless starts.isEmpty do
    let mut goal ← getMainGoal
    for c in (← instantiateMVars (← goal.getType)).getUsedConstants do
      if let some (_, eq) := starts.find? c then
        try
          let r ← goal.rewrite (← goal.getType) (Lean.mkConst eq)
          goal ← goal.replaceTargetEq r.eNew r.eqProof
        catch _ => pure ()
    replaceMainGoal [goal]
  evalTactic (← `(tactic| set_option synthInstance.maxSize 8192 in decide +kernel))

/-- A character that can begin a name. -/
private def isNameStart (c : Char) : Bool := isIdFirst c

/-- A character that can continue a name; the dot is counted, so that a qualified name is one
word. -/
private def isNameRest (c : Char) : Bool := isIdRest c || c == '.'

/-- What `Repr` printed, with every field name that `isKeyword` holds of put in `«»`.

The derived `Repr` of a structure prints `{ field := value, ... }` with the field names bare.
A field whose name is a keyword of Lean (the property `open` of doors, trapdoors, fence gates
and barrels) is declared as `«open»`, and has to be written so to be read back. A field name is
recognised by the ` :=` after it; string and character literals are copied as they are. -/
def quoteKeywordFields (isKeyword : String → Bool) (str : String) : String := Id.run do
  let cs := str.toList.toArray
  let n := cs.size
  let mut out : String := ""
  let mut i := 0
  let mut inString := false
  while i < n do
    let c := cs[i]!
    if inString then
      out := out.push c
      if c == '\\' && i + 1 < n then
        out := out.push cs[i + 1]!
        i := i + 2
      else
        if c == '"' then inString := false
        i := i + 1
    else if c == '"' then
      inString := true
      out := out.push c
      i := i + 1
    else if c == '\'' then
      -- a character literal: `'x'`, or `'\…'` up to the quote that closes it (the escaped
      -- character may itself be a quote)
      let mut stop := i + 3
      if i + 1 < n && cs[i + 1]! == '\\' then
        stop := i + 3
        while stop < n && cs[stop]! != '\'' do
          stop := stop + 1
        stop := stop + 1
      stop := min n stop
      out := out ++ String.ofList (cs.extract i stop).toList
      i := stop
    else if isNameStart c then
      let mut j := i
      while j < n && isNameRest cs[j]! do
        j := j + 1
      let word := String.ofList (cs.extract i j).toList
      let isField := j + 2 < n && cs[j]! == ' ' && cs[j + 1]! == ':' && cs[j + 2]! == '='
      out := out ++ (if isField && isKeyword word then "«" ++ word ++ "»" else word)
      i := j
    else
      out := out.push c
      i := i + 1
  return out

/-- Whether `quoteKeywordFields` can change `str` at all: some ` :=` in it comes after a word
that `isKeyword` holds of. Most of what `Repr` prints has no such field, and this test, made
of library functions on strings, costs a small part of the walk through every character that
`quoteKeywordFields` is. -/
def hasKeywordField (isKeyword : String → Bool) (str : String) : Bool :=
  (str.splitOn " :=").dropLast.any fun piece =>
    let word := (piece.toList.reverse.takeWhile isNameRest).reverse
    (List.range word.length).any fun i => isKeyword (String.ofList (word.drop i))

/-- Parses what `Repr` printed as a term. A proof field is printed as `_`: it is replaced by
`by decide` (the bounds of an `IntRange`, in a repeater's delay or the power of redstone
dust). A field name that is a token of the grammar in use is put in `«»`
(`quoteKeywordFields`). -/
def parseRepr (str : String) : CoreM Term := do
  let tokens := Parser.getTokenTable (← getEnv)
  let isKeyword (w : String) : Bool := (tokens.find? w).isSome
  let str := if hasKeywordField isKeyword str then quoteKeywordFields isKeyword str else str
  let str := [",", " }", "}", "\n"].foldl
    (fun s close => s.replace (":= _" ++ close) (":= by decide" ++ close)) str
  match Parser.runParserCategory (← getEnv) `term str with
  | .ok stx => return ⟨stx⟩
  | .error e =>
    throwError "what `Repr` printed is not a term: {e}\n{String.ofList (str.toList.take 2000)}"

private unsafe def evalStringUnsafe (e : Expr) : MetaM String :=
  evalExpr String (mkConst ``String) e

/-- Runs compiled code for a closed term of type `String`. -/
@[implemented_by evalStringUnsafe]
private opaque evalString (e : Expr) : MetaM String

private unsafe def evalStringsUnsafe (e : Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (mkConst ``List [Lean.Level.zero]) (mkConst ``String)) e

/-- Runs compiled code for a closed term of type `List String`. -/
@[implemented_by evalStringsUnsafe]
private opaque evalStrings (e : Expr) : MetaM (List String)

/-- `lit% e` evaluates the closed term `e` with compiled code and elaborates what `Repr` prints
for the value. The result is a term written out in constructors; that it equals `e` is not
known to Lean and has to be proved (for a level: `Level.eq_of_beqBlocks (by circuit_decide)`). -/
elab "lit% " e:term : term <= ty => do
  let e ← elabTermEnsuringType e ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let str ← evalString (← mkAppM ``reprStr #[e])
  elabTermEnsuringType (← parseRepr str) ty

/-- `blk% "minecraft:lever[face=floor,facing=north,powered=false]"` is the block state with
that name, as a term written in constructors. The name is parsed when the file is elaborated;
the kernel never sees the string. The name has to be the one the game prints: every property,
in alphabetical order, and nothing else. -/
elab "blk% " s:str : term => do
  let some b := Block.parse? s.getString
    | throwError "not a block state: {s.getString}"
  unless toString b == s.getString do
    throwError "write the block state in full, as the game prints it: {b}"
  elabTermEnsuringType (← parseRepr (reprStr b)) (mkConst ``Block)

/-- `check_literals α : xs`, for a closed term `xs : List α`, checks the machinery behind
`lit%`, `blk%` and `checkpoints` on every value of the list: the value is printed by `Repr`,
what was printed is read back as a term of type `α` (`parseRepr`), and that term, evaluated,
has to print as the value did. The command fails at the first value that cannot be read back
or comes back changed. Compiled code does the evaluating: this is a test of the tools, not a
theorem. -/
syntax (name := checkLiteralsCmd) "check_literals " term:max " : " term : command

@[command_elab checkLiteralsCmd] def elabCheckLiterals : CommandElab := fun stx => do
  let ty : Term := ⟨stx[1]⟩
  let xs : Term := ⟨stx[3]⟩
  let strings := mkApp (mkConst ``List [Lean.Level.zero]) (mkConst ``String)
  let printed (xs : Term) : CommandElabM (List String) := liftTermElabM do
    let e ← elabTermEnsuringType (← `(List.map (fun x : $ty => reprStr x) $xs)) strings
    synthesizeSyntheticMVarsNoPostponing
    evalStrings (← instantiateMVars e)
  let mut rest ← printed xs
  if rest.isEmpty then throwErrorAt xs "the list is empty: nothing was checked"
  while !rest.isEmpty do
    let chunk := rest.take 32
    rest := rest.drop 32
    let lits ← chunk.toArray.mapM fun s => liftCoreM (parseRepr s)
    let back ← printed (← `([$lits,*]))
    for (s, s') in chunk.zip back do
      unless s == s' do
        throwErrorAt xs "a value changed when it was written out and read back:\n{s}\nbecame\n{s'}"
    unless back.length == chunk.length do
      throwErrorAt xs "values were lost when they were written out and read back"

/-- For each game tick of the schedule `s` played from `l`: its inputs, and the level after
it. -/
def levelTrace (r : Rules) : Schedule → Level → List (List Input × Level)
  | [], _ => []
  | is :: s, l =>
    let l' := r.stepWith is l
    (is, l') :: levelTrace r s l'

private unsafe def evalTraceUnsafe (e : Expr) :
    MetaM (Redstone.Level × List (List Input × Redstone.Level)) := do
  let level := Lean.mkConst ``Redstone.Level
  let prod := Lean.mkConst ``Prod [.zero, .zero]
  let list := Lean.mkConst ``List [.zero]
  let pair := mkApp2 prod (mkApp list (Lean.mkConst ``Redstone.Input)) level
  evalExpr (Redstone.Level × List (List Input × Redstone.Level))
    (mkApp2 prod level (mkApp list pair)) e

/-- Runs compiled code for a closed term: a level, and the trace of a schedule played on it. -/
@[implemented_by evalTraceUnsafe]
private opaque evalTrace (e : Expr) :
    MetaM (Redstone.Level × List (List Input × Redstone.Level))

/-- `Eq.refl true`: the proof of a kernel evaluation. -/
private def reflTrue : Expr :=
  mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.succ .zero]) (Lean.mkConst ``Bool)
    (Lean.mkConst ``Bool.true)

/-- The type `Block`. -/
private def blockTy : Expr := Lean.mkConst ``Redstone.Block

/-- The terms made so far from what `Repr` printed, by the kind of value and by what was
printed. -/
private abbrev Literals := Std.HashMap String Expr

/-- The term of type `ty` that `Repr` prints as `str`, read back (`parseRepr`). `kind` names
the type in the table of the terms made before: a value that was met before, a block or a
block entity or a field of a level, is not parsed and elaborated again. -/
private def reprExpr (cache : Literals) (kind : String) (ty : Expr) (str : String) :
    TermElabM (Expr × Literals) := do
  let key := kind ++ ":" ++ str
  if let some e := cache[key]? then return (e, cache)
  let stx ← parseRepr str
  let e ← withSynthesize <| elabTermEnsuringType stx ty
  let e ← instantiateMVars e
  return (e, cache.insert key e)

/-- The term of a trie in constructors; its values are of the type `ty`, read back from what
`Repr` prints for them. -/
private def trieExpr {α : Type} [Repr α] (kind : String) (ty : Expr) (cache : Literals) :
    Trie α → TermElabM (Expr × Literals)
  | .leaf => return (mkApp (Lean.mkConst ``Redstone.Trie.leaf) ty, cache)
  | .node l v r => do
    let (l, cache) ← trieExpr kind ty cache l
    let (v, cache) ← match v with
      | none => pure (mkApp (Lean.mkConst ``Option.none [Lean.Level.zero]) ty, cache)
      | some x => do
        let (x, cache) ← reprExpr cache kind ty (reprStr x)
        pure (mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) ty x, cache)
    let (r, cache) ← trieExpr kind ty cache r
    return (mkApp4 (Lean.mkConst ``Redstone.Trie.node) ty l v r, cache)

/-- What `Repr` prints for the fields of a level that a checkpoint writes as they are printed,
by the name of the field: every field but the two worlds (constants of their own), the block
entities (written as a trie) and the entities (a checkpoint has none). A field of `Level` that
is not listed here makes the command `checkpoints` fail, with a message that says so. -/
def fieldReprs (l : Redstone.Level) : List (Name × String) :=
  [(`blockEntityTickers, reprStr l.blockEntityTickers),
    (`pendingBlockEntityTickers, reprStr l.pendingBlockEntityTickers),
    (`tickingBlockEntities, reprStr l.tickingBlockEntities),
    (`handlingTick, reprStr l.handlingTick),
    (`tickedBlockEntities, reprStr l.tickedBlockEntities),
    (`ticks, reprStr l.ticks), (`ticksToRun, reprStr l.ticksToRun),
    (`subTickCount, reprStr l.subTickCount), (`blockEvents, reprStr l.blockEvents),
    (`nextEntityIndex, reprStr l.nextEntityIndex), (`gameTime, reprStr l.gameTime),
    (`random, reprStr l.random), (`lootSequences, reprStr l.lootSequences),
    (`updateStack, reprStr l.updateStack), (`updatesAdded, reprStr l.updatesAdded),
    (`updateCount, reprStr l.updateCount), (`overflow, reprStr l.overflow),
    (`recentTorchToggles, reprStr l.recentTorchToggles), (`dayTime, reprStr l.dayTime),
    (`advanceTime, reprStr l.advanceTime), (`weather, reprStr l.weather),
    (`playerMenu, reprStr l.playerMenu), (`fluidTicks, reprStr l.fluidTicks),
    (`fluidTicksToRun, reprStr l.fluidTicksToRun), (`randValue, reprStr l.randValue),
    (`randomTickSpeed, reprStr l.randomTickSpeed), (`blockDrops, reprStr l.blockDrops),
    (`randomTickBox, reprStr l.randomTickBox),
    (`randomSourceCount, reprStr l.randomSourceCount),
    (`fireSpreadRadiusAroundPlayer, reprStr l.fireSpreadRadiusAroundPlayer),
    (`blockEntityTickerStates, reprStr l.blockEntityTickerStates)]

/-- The term of the level `l` without its two worlds, `Level.mk` applied to its fields written
out: what a checkpoint is `Level.withWorlds` of. The two worlds are the empty world here. The
block entities are a trie in constructors, as the worlds are, so that the kernel reads the map
without building it; `Trie.wf_of_wfb` is its proof of being a map, checked by evaluation. -/
private def restExpr (cache : Literals) (l : Redstone.Level) : TermElabM (Expr × Literals) := do
  let reprs := fieldReprs l
  let mut cache := cache
  let mut args : Array Expr := #[]
  let mut type := (← getConstInfo ``Redstone.Level.mk).type
  while type.isForall do
    let field := type.bindingName!
    let ty := type.bindingDomain!
    type := type.bindingBody!
    if field == `world || field == `lightWorld then
      args := args.push (Lean.mkConst ``Redstone.World.empty)
    else if field == `entities then
      args := args.push (mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) ty.appArg!)
    else if field == `blockEntities then
      let entity := ty.appArg!
      let (tree, cache') ← trieExpr "block entity" entity cache l.blockEntities.tree
      cache := cache'
      args := args.push <| mkApp3 (Lean.mkConst ``Redstone.PosMap.mk) entity tree
        (mkApp3 (Lean.mkConst ``Redstone.Trie.wf_of_wfb) entity tree reflTrue)
    else
      let some str := reprs.lookup field
        | throwError "checkpoints: `Redstone.Proof.fieldReprs` lacks the field `{field}` of \
            `Level`"
      let (e, cache') ← reprExpr cache s!"field {field}" ty str
      cache := cache'
      args := args.push e
  return (mkAppN (Lean.mkConst ``Redstone.Level.mk) args, cache)

/-- The term of an input, written out; none for `summon`, whose position is in `Float`. -/
private def inputExpr (cache : Literals) : Input → TermElabM (Option (Expr × Literals))
  | .use p face => do
    let (p, cache) ← reprExpr cache "pos" (Lean.mkConst ``Redstone.Pos) (reprStr p)
    let (face, cache) ←
      reprExpr cache "direction" (Lean.mkConst ``Redstone.Direction) (reprStr face)
    return some (mkApp2 (Lean.mkConst ``Redstone.Input.use) p face, cache)
  | .useItem p face item => do
    let (p, cache) ← reprExpr cache "pos" (Lean.mkConst ``Redstone.Pos) (reprStr p)
    let (face, cache) ←
      reprExpr cache "direction" (Lean.mkConst ``Redstone.Direction) (reprStr face)
    return some (mkApp3 (Lean.mkConst ``Redstone.Input.useItem) p face (mkStrLit item), cache)
  | .set p b flags => do
    let (p, cache) ← reprExpr cache "pos" (Lean.mkConst ``Redstone.Pos) (reprStr p)
    let (b, cache) ← reprExpr cache "block" blockTy (reprStr b)
    return some (mkApp3 (Lean.mkConst ``Redstone.Input.set) p b (mkNatLit flags), cache)
  | .destroy p drop => do
    let (p, cache) ← reprExpr cache "pos" (Lean.mkConst ``Redstone.Pos) (reprStr p)
    return some (mkApp2 (Lean.mkConst ``Redstone.Input.destroy) p (toExpr drop), cache)
  | .kill index =>
    return some (mkApp (Lean.mkConst ``Redstone.Input.kill) (mkNatLit index), cache)
  | .summon .. => return none

/-- The term of a schedule, a list of lists of inputs written out; none if it has an input
that cannot be written out. -/
private def scheduleExpr (cache : Literals) (s : List (List Input)) :
    TermElabM (Option (Expr × Literals)) := do
  let input := Lean.mkConst ``Redstone.Input
  let inputs := mkApp (Lean.mkConst ``List [.zero]) input
  let mut cache := cache
  let mut ticks : Array Expr := #[]
  for is in s do
    let mut terms : Array Expr := #[]
    for i in is do
      let some (e, cache') ← inputExpr cache i | return none
      cache := cache'
      terms := terms.push e
    ticks := ticks.push (← mkListLit input terms.toList)
  return some (← mkListLit inputs ticks.toList, cache)

/-- What the command `checkpoints` remembers from one game tick to the next. -/
private structure Worlds where
  /-- The terms of the blocks, the block entities and the fields of a level met so far. -/
  literals : Literals := {}
  /-- The worlds written out so far, by what `Repr` prints, with the names of their
  constants. -/
  byRepr : Std.HashMap String Name := {}
  /-- The worlds of the last two checkpoints: most worlds are one of these. -/
  recent : Array (Redstone.World × Name) := #[]

/-- The constant that is the world `w` written out: the one made for an equal world before, or
a new one, `prefix_world_j`, whose value is `World.ofTree` of the trie in constructors. The
kernel checks once, here, that the trie is the cells of a world; reading the constant later
unfolds to the trie as it is written. -/
private def worldConst (prefix_ : Name) (ws : Worlds) (w : Redstone.World) :
    CommandElabM (Name × Worlds) := do
  if let some (_, c) := ws.recent.find? (·.1 == w) then return (c, ws)
  let key := reprStr w
  let remember (c : Name) (ws : Worlds) : Worlds :=
    let recent := ws.recent.push (w, c)
    { ws with recent := if recent.size > 4 then recent.extract (recent.size - 4) recent.size
                        else recent }
  if let some c := ws.byRepr[key]? then return (c, remember c ws)
  let c := prefix_.appendAfter s!"_world_{ws.byRepr.size + 1}"
  let (tree, literals) ← liftTermElabM <| trieExpr "block" blockTy ws.literals w.cells.tree
  let value := mkApp2 (Lean.mkConst ``Redstone.World.ofTree) tree reflTrue
  let env ← getEnv
  liftCoreM <| addAndCompile <| .defnDecl
    { name := c, levelParams := [], type := Lean.mkConst ``Redstone.World, value
      hints := .regular (getMaxHeight env value + 1), safety := .safe }
  return (c, remember c { ws with literals, byRepr := ws.byRepr.insert key c })

/-- How a step lemma shows that one of the two worlds of the level after the tick is the
constant of the checkpoint. -/
private inductive WorldProof
  /-- The kernel finds the two definitionally equal without evaluating a comparison: the tick
  did not touch the field, which is then the constant of the checkpoint before. -/
  | same
  /-- The kernel evaluates `World.beq`. -/
  | compare
  deriving DecidableEq

/-- The heartbeats (in thousands) the kernel gets for a step lemma that takes a world to be
untouched when its blocks are the same as before the tick. If the tick changed blocks and
changed them back the kernel may not find that quickly; the lemma is then proved again with
the comparison. -/
private def sameWorldHeartbeats : Nat := 2000

/-- The heartbeats (in thousands) the kernel gets to find a schedule equal to the same schedule
written out. -/
private def scheduleHeartbeats : Nat := 5000

/-- `checkpoints name := schedule from level`, where `schedule : Schedule` and `level : Level`
are the names of two definitions, plays the schedule on the level and adds, for every game tick
`k` from `1` to the length `n` of the schedule:

* `name_k : Level`, the level after `k` game ticks, written out as a term;
* `name_step_k : rules.stepWith (schedule.inputsAt (k - 1)) name_(k-1) = name_k`, where
  `name_0` is `level` itself: the inputs of tick `k` and then one game tick take the previous
  checkpoint to this one. Proved by kernel evaluation, one tick at a time;
* `name_run_k : rules.runSchedule (schedule.take k) level = name_k`;

and `name_run : rules.runSchedule schedule level = name_n`, with
`name_length : schedule.length = n`.

A checkpoint is `Level.withWorlds rest world lightWorld` (`Redstone.Proof.Checkpoint`). The two
worlds are constants `name_world_j`, each the trie of its cells written out, and checkpoints
with the same blocks share them; `rest` is everything else, as `Repr` prints it. So a game
tick that changes no block adds no world, and its step lemma compares none: the kernel finds
the world of the level after the tick to be the constant it was before. A world that did
change is compared with `World.beq`.

Unless `level` is itself a checkpoint, the first run from it also writes it out:
`name_start : Level`, with `name_start_eq : level = name_start`, checked by evaluating `level`
once. The step lemma of the first game tick is proved from the literal, and so is that of
every later `checkpoints` from the same `level`, in this file or in one that imports it: a
level given as `Level.ofCells [...]` is built once and not once for every run.

The schedule is written out as well, `name_inputs` with `name_inputs_eq : schedule =
name_inputs`, unless one of its inputs is a `summon`: the step lemmas read the inputs of their
game tick from the literal, and do not evaluate the definition of the schedule each time.

`checkpoints (timing) name := ...` also reports, for every game tick, how long the literal, the
step lemma (the kernel evaluation of the tick) and the joining lemma took, and how the two
worlds were shown to be those of the checkpoint (`same` or `compare`, world then light).

The lemmas are checked one after the other whatever `Elab.async` says. The command fails when
a level along the run has an entity, and unless `name_run` depends only on the standard
axioms. -/
syntax (name := checkpointsCmd)
  "checkpoints " ("(" &"timing" ") ")? ident " := " ident " from " ident : command

@[command_elab checkpointsCmd] def elabCheckpoints : CommandElab := fun stx => do
  let timing := !stx[1].isNone
  let name : Ident := ⟨stx[2]⟩
  let sched : Ident := ⟨stx[4]⟩
  let init : Ident := ⟨stx[6]⟩
  let (first, trace) ← liftTermElabM do
    let e ← elabTerm (← `(($init, Redstone.Proof.levelTrace Redstone.rules $sched $init))) none
    synthesizeSyntheticMVarsNoPostponing
    evalTrace (← instantiateMVars e)
  if trace.isEmpty then throwErrorAt sched "the schedule has no game tick"
  let n := trace.length
  let ns ← getCurrNamespace
  let full (suffix : String) : Name := ns ++ name.getId.appendAfter suffix
  let ident (suffix : String) : Ident := mkIdentFrom name (name.getId.appendAfter suffix)
  let hadErrors := (← get).messages.hasErrors
  let sync {α} (x : CommandElabM α) : CommandElabM α :=
    withScope (fun sc => { sc with opts := Lean.Elab.async.set sc.opts false }) x
  -- The names the command declares besides the checkpoints and their lemmas must be free.
  for suffix in ["_length", "_inputs", "_inputs_eq", "_start", "_start_eq", "_world_1"] do
    if (← getEnv).contains (full suffix) then
      throwErrorAt name "`{full suffix}` is declared already: `checkpoints` needs the name"
  -- The length of the schedule, evaluated once: the joining lemmas need `k < schedule.length`.
  let length := ident "_length"
  sync <| elabCommand (← `(command|
    theorem $length : List.length $sched = $(Syntax.mkNumLit (toString n)) := by decide +kernel))
  if !hadErrors && (← get).messages.hasErrors then
    throwErrorAt sched "the length of the schedule could not be evaluated"
  let levelTy := Lean.mkConst ``Redstone.Level
  let worldTy := Lean.mkConst ``Redstone.World
  let scheduleTy := Lean.mkConst ``Redstone.Schedule
  let refl (ty e : Expr) : Expr := mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.succ .zero]) ty e
  -- `stepWith (inputsAt schedule k) prev = level`, as the lemma states it
  let stepType (k : Nat) (prev level : Ident) : CommandElabM Expr := liftTermElabM do
    let t ← elabType (← `(Redstone.Rules.stepWith Redstone.rules
      (Redstone.Schedule.inputsAt $sched $(Syntax.mkNumLit (toString k))) $prev = $level))
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  -- the parts of a checkpoint, `Level.withWorlds rest world lightWorld`
  let parts (c : Name) : CommandElabM (Option (Expr × Expr × Expr)) := do
    let some info := (← getEnv).find? c | return none
    let some v := info.value? | return none
    unless v.isAppOfArity ``Redstone.Level.withWorlds 3 do return none
    let args := v.getAppArgs
    return some (args[0]!, args[1]!, args[2]!)
  -- `a = Level.withWorlds rest world lightWorld`, by evaluation of `a`
  let equation (a : Expr) (p : Expr × Expr × Expr) (hw hl : WorldProof) : Expr :=
    let (rest, w, lw) := p
    let field (f : Name) (c : Expr) : WorldProof → Expr
      | .same => refl worldTy c
      | .compare =>
        mkApp3 (Lean.mkConst ``Redstone.World.eq_of_beq) (mkApp (Lean.mkConst f) a) c reflTrue
    mkAppN (Lean.mkConst ``Redstone.Level.eq_withWorlds)
      #[a, rest, w, lw, field ``Redstone.Level.world w hw,
        field ``Redstone.Level.lightWorld lw hl, reflTrue]
  let addTheorem (c : Name) (type value : Expr) (heartbeats : Option Nat) : CommandElabM Unit :=
    sync <| liftCoreM <|
      withOptions (fun o => match heartbeats with
        | some h => Lean.maxHeartbeats.set o h
        | none => o) <|
      addDecl <| .thmDecl { name := c, levelParams := [], type, value }
  -- Defines the checkpoint `c` for the level `l`, `Level.withWorlds rest world lightWorld`, and
  -- gives its three parts.
  let define (ws : Worlds) (c : Name) (l : Redstone.Level) :
      CommandElabM (Worlds × Expr × Expr × Expr) := do
    let (w, ws) ← sync <| worldConst (full "") ws l.world
    let (lw, ws) ← sync <| worldConst (full "") ws l.lightWorld
    let (rest, literals) ← liftTermElabM <| restExpr ws.literals l
    let p := (rest, Lean.mkConst w, Lean.mkConst lw)
    let value := mkApp3 (Lean.mkConst ``Redstone.Level.withWorlds) rest p.2.1 p.2.2
    let env ← getEnv
    sync <| liftCoreM <| addAndCompile <| .defnDecl
      { name := c, levelParams := [], type := levelTy, value
        hints := .regular (getMaxHeight env value + 1), safety := .safe }
    addDeclarationRangesFromSyntax c stx name
    return ({ ws with literals }, p)
  let mut ws : Worlds := {}
  let mut times : Array (Nat × Nat × Nat × Nat × String) := #[]
  let schedName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo sched
  let schedE := Lean.mkConst schedName
  -- The schedule written out, `name_inputs`, with `name_inputs_eq : schedule = name_inputs`.
  -- The step lemmas read the inputs of their game tick from it: evaluating the schedule as
  -- it is defined, again in every lemma, costs more than the game tick when the schedule is
  -- long. `inputs` is the schedule itself, and `inputsEq` is `rfl`, when it cannot be written
  -- out or the kernel does not find the two equal within its heartbeats.
  let mut inputs := schedE
  let mut inputsEq := refl scheduleTy schedE
  if let some (lit, literals) ← liftTermElabM <| scheduleExpr ws.literals (trace.map (·.1)) then
    ws := { ws with literals }
    let saved ← getEnv
    try
      sync <| liftCoreM <| addAndCompile <| .defnDecl
        { name := full "_inputs", levelParams := [], type := scheduleTy, value := lit
          hints := .regular (getMaxHeight saved lit + 1), safety := .safe }
      let c := Lean.mkConst (full "_inputs")
      addTheorem (full "_inputs_eq") (← liftTermElabM <| mkEq schedE c) (refl scheduleTy schedE)
        (some scheduleHeartbeats)
      inputs := c
      inputsEq := Lean.mkConst (full "_inputs_eq")
    catch _ =>
      setEnv saved
  -- The level before the first game tick, written out: `init` itself if it is a checkpoint,
  -- the literal an earlier run from `init` made, or a new one, `name_start`, with
  -- `name_start_eq : init = name_start`. Without one (`init` has an entity) the first step is
  -- evaluated from `init`.
  let initName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo init
  let initE := Lean.mkConst initName
  let mut start := initE
  let mut startEq := refl levelTy initE
  let mut written := true
  if (← parts initName).isSome then
    pure ()
  else if let some (lit, eq) := (startLiteralExt.getState (← getEnv)).find? initName then
    start := Lean.mkConst lit
    startEq := Lean.mkConst eq
  else if first.entities.isEmpty then
    let (ws', p) ← define ws (full "_start") first
    ws := ws'
    start := Lean.mkConst (full "_start")
    addTheorem (full "_start_eq") (← liftTermElabM <| mkEq initE start)
      (equation initE p .compare .compare) none
    startEq := Lean.mkConst (full "_start_eq")
    modifyEnv (startLiteralExt.addEntry · (initName, full "_start", full "_start_eq"))
  else
    written := false
  if !hadErrors && (← get).messages.hasErrors then
    throwErrorAt name "the initial level could not be written out"
  let mut prev := init
  let mut before := first
  let mut k : Nat := 0
  for (is, l) in trace do
    k := k + 1
    unless l.entities.isEmpty do
      throwErrorAt name "the level after game tick {k} has an entity: it cannot be a checkpoint"
    let level := ident s!"_{k}"
    let t₀ ← IO.monoMsNow
    let (ws', p) ← define ws (full s!"_{k}") l
    ws := ws'
    let t₁ ← IO.monoMsNow
    -- The step, checked by the kernel. The lemma is about `schedule` and the level before
    -- under the names the file gave them; the evaluation is about the schedule and the level
    -- written out, and `Rules.stepWith_congr` takes the one to the other.
    let type ← stepType (k - 1) prev level
    let some (_, lhs, rhs) := type.eq? | throwErrorAt name "internal error: not an equation"
    let #[r, at_, prevE] := lhs.getAppArgs
      | throwErrorAt name "internal error: not a step"
    let from_ := if k == 1 then start else prevE
    let a := mkApp3 lhs.getAppFn r (mkApp2 at_.getAppFn inputs at_.appArg!) from_
    let value (hw hl : WorldProof) : Expr :=
      mkAppN (Lean.mkConst ``Redstone.Rules.stepWith_congr)
        #[r, schedE, inputs, prevE, from_, rhs, at_.appArg!, inputsEq,
          if k == 1 then startEq else refl levelTy prevE, equation a p hw hl]
    let step := full s!"_step_{k}"
    -- The light engine sees, in a tick without inputs, the blocks of the level before:
    -- `Level.tick` copies the world there before anything else, and nothing else writes the
    -- field, so it is, as a term, the world constant of the level before (or, in a first
    -- tick from a literal another run made, a constant with the same trie). That needs no
    -- heartbeats to see and no second proof. The world itself is different: equal blocks
    -- do not say that the tick wrote none.
    let fromLiteral := k > 1 || written
    let hl : WorldProof :=
      if fromLiteral && is.isEmpty && l.lightWorld == before.world then .same else .compare
    let light := if hl == .same then "same" else "compare"
    let mut how := s!"compare/{light}"
    if fromLiteral && l.world == before.world then
      how := s!"same/{light}"
      let saved ← getEnv
      try
        addTheorem step type (value .same hl) (some sameWorldHeartbeats)
      catch _ =>
        setEnv saved
        how := how ++ s!", again compare/{light}"
        addTheorem step type (value .compare hl) none
    else
      addTheorem step type (value .compare hl) none
    let t₂ ← IO.monoMsNow
    let run := ident s!"_run_{k}"
    let this := Syntax.mkNumLit (toString k)
    let runCmd ←
      if k = 1 then
        `(command|
          theorem $run : Redstone.Rules.runSchedule Redstone.rules
              (List.take $this $sched) $init = $level :=
            Redstone.Rules.runSchedule_take_one $(ident s!"_step_{k}")
              (Nat.lt_of_lt_of_eq (by decide) (Eq.symm $length)))
      else
        `(command|
          theorem $run : Redstone.Rules.runSchedule Redstone.rules
              (List.take $this $sched) $init = $level :=
            Redstone.Rules.runSchedule_take_succ (k := $(Syntax.mkNumLit (toString (k - 1))))
              $(ident s!"_run_{k - 1}") $(ident s!"_step_{k}")
              (Nat.lt_of_lt_of_eq (by decide) (Eq.symm $length)))
    sync <| elabCommand runCmd
    times := times.push (t₁ - t₀, t₂ - t₁, (← IO.monoMsNow) - t₂, k, how)
    if !hadErrors && (← get).messages.hasErrors then
      throwErrorAt name "game tick {k} could not be checked"
    prev := level
    before := l
  let total := ident "_run"
  let lastRun := ident s!"_run_{n}"
  let totalCmd ← `(command|
    theorem $total : Redstone.Rules.runSchedule Redstone.rules $sched $init = $prev :=
      Redstone.Rules.runSchedule_of_take $lastRun $length)
  sync <| elabCommand totalCmd
  if !hadErrors && (← get).messages.hasErrors then
    throwErrorAt name "the run could not be joined"
  elabCommand (← `(command| assert_standard_axioms $total))
  if timing then
    let lines := times.toList.map fun (lit, step, run, k, how) =>
      s!"tick {k}: literal {lit} ms, step {step} ms ({how}), joining {run} ms"
    let sum (f : Nat × Nat × Nat × Nat × String → Nat) := times.foldl (· + f ·) 0
    let schedule := if inputs == schedE then "as it is defined" else "written out"
    logInfoAt name s!"{n} checkpoints, {ws.byRepr.size} worlds, the schedule {schedule}: \
      literals {sum (·.1)} ms, steps {sum (·.2.1)} ms, joining {sum (·.2.2.1)} ms\n\
      {"\n".intercalate lines}"

end Redstone.Proof
