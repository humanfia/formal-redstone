import Runner
import RedstoneProps.QuiescentLevelStaysForever.Circuit
-- THEOREM IMPORTS (export.sh writes one import per theorem module here)

/-!
# Every proved circuit as a scenario for the real server

The theorems of `formal/RedstoneProps` are statements about the model. This file turns each run
they talk about into a scenario of the conformance tests (`conformance/data/FORMAT.md`), so that
the real server can be asked what it does with the same blocks and the same inputs.

It is a script and not part of a library: `export.sh` copies it, adds an import for every
*theorem module*, and elaborates the copy; the last command of the file does the work. Nothing
here is trusted by any theorem.

The theorem modules are the modules of `formal/RedstoneProps` that `modules.tsv` does not list:
that file names the generic lemmas and the proof foundation (`lemmas`), the specifications,
observations and open problems (`specs`), and the four exhaustive entries (`exhaustive`). So a
new entry is a theorem module, and is exported, as soon as it exists; a new entry of lemmas or
specifications is added to `modules.tsv`.

## What is exported

The script goes through the statement of every theorem of the theorem modules and looks for *runs*: terms built from an initial level with `Rules.runSchedule`,
`Rules.stepWith`, `Rules.steps`, `Rules.step` and `Rules.input`, and for `Rules.Cycle l period
dc`, which is a claim about `period` more game ticks. Definitions of the proof files are unfolded
on the way, so `opened := rules.stepWith [...] circuit` is a run from `circuit`, and a statement
written with a predicate of its file (`Adds a b n`) is read through it. So nothing has to be
registered: a new theorem file is exported as soon as it exists.

* A run under binders is exported once for every value of the bound variables it mentions: both
  Booleans, every element of a `Fin k`, and `foreverTicks` for a natural number. Runs with other
  variables (a lemma about an arbitrary level) are reported and skipped. The number of ticks of
  `Rules.steps n` with a bound `n` ("for ever") becomes `foreverTicks` game ticks.
* A cycle certificate adds two periods.
* The initial level has to be a raw load, as `Level.ofCells` builds it: game time zero, nothing
  scheduled, no entity. A run from another level is exported when that level is a checkpoint of
  a run (`checkpoints`, or a theorem `runSchedule s l = c`): it is then the continuation of that
  run, and the scenario starts from the raw level with the inputs of both. Otherwise it is
  reported and skipped.
* A run that is a prefix of another run from the same level is dropped.

For every initial level there are two more scenarios, which ask the server whether the level is
at rest: `…--settle-idle` leaves it alone for `settleTicks` game ticks, `…--settle-poke` first
gives every block a block update (`pokeInputs`). `readme.py` compares the two
traces. The two scenarios of a level have the same number in the note column of `INDEX.tsv`.

## The scenario

The blocks of the level are written in the canonical form, the ticking block entities first and
in ticking order (the server ticks block entities in the order of creation). A block entity that
differs from a fresh one is written as SNBT; the script checks that the model reads its own SNBT
back as the same block entity. The inputs become the actions of their tick. The box is the
bounding box of the initial blocks, the positions of the actions and the blocks of all
checkpoint levels of the run (`checkpoints`), with a margin.

When a trace exists already, frame 0 of the trace (from which the runner starts the model) is
compared with the theorem's level: blocks, block entities (saved data), ticking order, and
nothing scheduled. So the runner agreeing on the scenario means the model, started from the
theorem's level and given the theorem's inputs, does what the server does.

Output, in the directory named by `THEOREM_SCENARIOS_OUT` (`export.sh` gives a scratch
directory and then sorts the files into `conformance/data/scenarios/theorems` and
`conformance/data/pending/scenarios/theorems`): one `<name>.json` per run and `INDEX.tsv` (scenario,
ticks, frame-0 check, modules, level, schedule, note, theorems). The traces are looked for in
the directories of `THEOREM_TRACES` (separated by `:`), and the modules that are not theorem
modules are read from the file `THEOREM_MODULES` (`modules.tsv`); `export.sh` sets all three.
Messages about what was skipped go to the standard output.
-/

open Lean Meta Elab Command
open Redstone

namespace Redstone.TheoremScenarios

/-- The number of game ticks exported for a claim about every number of ticks. -/
def foreverTicks : ℕ := 20

/-- A cycle certificate is exported as this many periods, at most `cycleCap` game ticks. -/
def cyclePeriods : ℕ := 2

def cycleCap : ℕ := 600

/-! ### Finding the runs -/

/-- A piece of a run, after the initial level. -/
inductive Seg
  /-- `Rules.runSchedule r s`. -/
  | sched (s : Expr)
  /-- `Rules.stepWith r is`. -/
  | inputs (is : Expr)
  /-- `Rules.input r i`. -/
  | input (i : Expr)
  /-- `Rules.steps r n`. -/
  | idle (n : Expr)
  /-- `Rules.Cycle r _ period _`. -/
  | cycle (period : Expr)

def Seg.expr : Seg → Expr
  | .sched e | .inputs e | .input e | .idle e | .cycle e => e

def Seg.map (f : Expr → Expr) : Seg → Seg
  | .sched e => .sched (f e)
  | .inputs e => .inputs (f e)
  | .input e => .input (f e)
  | .idle e => .idle (f e)
  | .cycle e => .cycle (f e)

/-- A run as it is written in a statement: the initial level and the pieces, first to last. -/
structure RawRun where
  base : Expr
  segs : Array Seg

/-- Reads `e` as a run. Definitions from this project are unfolded as long as that gives a
run. -/
partial def compile (env : Environment) (e : Expr) (fuel : ℕ := 8) : Option RawRun :=
  let e := e.consumeMData
  let chain (l : Expr) (seg : Seg) : Option RawRun :=
    match compile env l with
    | some r => some { r with segs := r.segs.push seg }
    | none => some ⟨l, #[seg]⟩
  match e.getAppFn, e.getAppArgs with
  | .const ``Rules.runSchedule _, #[_, s, l] => chain l (.sched s)
  | .const ``Rules.stepWith _, #[_, is, l] => chain l (.inputs is)
  | .const ``Rules.steps _, #[_, n, l] => chain l (.idle n)
  | .const ``Rules.step _, #[_, l] => chain l (.idle (mkNatLit 1))
  | .const ``Rules.input _, #[_, i, l] => chain l (.input i)
  | .const c us, args =>
    if fuel = 0 || !(`Redstone).isPrefixOf c then none
    else
      match env.find? c with
      | some (.defnInfo d) =>
        if d.levelParams.length ≠ us.length then none
        else
          let v := (d.value.instantiateLevelParams d.levelParams us).beta args
          compile env v (fuel - 1)
      | _ => none
  | _, _ => none

/-- A run found in a statement, with the types of the binders it is under (innermost first). -/
structure Found where
  run : RawRun
  binders : List Expr
  thm : Name

/-- The definition `c` applied to `args`, unfolded, when `c` is a definition of a module for which
`unfoldable` holds (a theorem module, or one of the kind `lemmas` in `modules.tsv`): a statement
may be written with a predicate of its file (`Adds a b n`, a cycle certificate of its own). -/
def unfoldProofDef (unfoldable : Name → Bool) (env : Environment) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c us =>
    match env.find? c, env.getModuleIdxFor? c with
    | some (.defnInfo d), some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if unfoldable m && d.levelParams.length == us.length &&
          -- A level is read by `compile`; a checkpoint is a literal with nothing to find.
          !d.type.getForallBody.isConstOf ``Redstone.Level then
        some ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs)
      else none
    | _, _ => none
  | _ => none

/-- What `visit` has seen and found. -/
structure Visited where
  seen : Std.HashSet (Expr × List Expr × ℕ) := {}
  found : Array Found := #[]

/-- Collects the runs of `e`. A run is not searched for runs inside it. A term is looked at once
for the same binders and fuel: a long list literal is elaborated with shared pieces, and without
this the search through one took minutes. -/
partial def visitM (unfoldable : Name → Bool) (env : Environment) (thm : Name) (e : Expr)
    (binders : List Expr) (fuel : ℕ) : StateM Visited Unit := do
  match e with
  | .mdata _ b => visitM unfoldable env thm b binders fuel
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .lit .. => pure ()
  | _ =>
    let key := (e, binders, fuel)
    if (← get).seen.contains key then return
    modify fun v => { v with seen := v.seen.insert key }
    match e with
    | .forallE _ t b _ | .lam _ t b _ =>
      visitM unfoldable env thm t binders fuel
      visitM unfoldable env thm b (t :: binders) fuel
    | .letE _ t v b _ =>
      visitM unfoldable env thm t binders fuel
      visitM unfoldable env thm v binders fuel
      visitM unfoldable env thm (b.instantiate1 v) binders fuel
    | .proj _ _ b => visitM unfoldable env thm b binders fuel
    | .const .. =>
      match fuel, unfoldProofDef unfoldable env e with
      | fuel + 1, some v => visitM unfoldable env thm v binders fuel
      | _, _ => pure ()
    | .app .. =>
      match e.getAppFn, e.getAppArgs with
      | .const ``Rules.Cycle _, #[_, l, period, _] =>
        let r : RawRun :=
          match compile env l with
          | some r => { r with segs := r.segs.push (.cycle period) }
          | none => ⟨l, #[.cycle period]⟩
        modify fun v => { v with found := v.found.push ⟨r, binders, thm⟩ }
      | f, args =>
        match compile env e with
        | some r => modify fun v => { v with found := v.found.push ⟨r, binders, thm⟩ }
        | none =>
          for a in args do visitM unfoldable env thm a binders fuel
          match fuel, unfoldProofDef unfoldable env e with
          | fuel + 1, some v => visitM unfoldable env thm v binders fuel
          | _, _ => visitM unfoldable env thm f binders 0
    | _ => pure ()

/-- The runs of the statement `e`, in the order in which they are met. -/
def visit (unfoldable : Name → Bool) (env : Environment) (thm : Name) (e : Expr) : Array Found :=
  ((visitM unfoldable env thm e [] 4).run {}).2.found

/-- The name ends in `_step_<k>` or `_run_<k>`: a lemma of `checkpoints` about one game tick or
about a prefix of the run, which the lemma `_run` covers. -/
def isCheckpointLemma (env : Environment) (n : Name) : Bool :=
  match n with
  | .str pre s =>
    let parts := s.splitOn "_"
    match parts.reverse with
    | k :: kind :: stem =>
      k.isNat && (kind == "step" || kind == "run") && !stem.isEmpty &&
        env.contains (.str pre ("_".intercalate (stem.reverse ++ [k])))
    | _ => false
  | _ => false

/-! ### Evaluating -/

unsafe def evalLevel (e : Expr) : MetaM Level := evalExpr Level (mkConst ``Redstone.Level) e

unsafe def evalSchedule (e : Expr) : MetaM Schedule :=
  evalExpr Schedule (mkConst ``Redstone.Schedule) e

unsafe def evalInputs (e : Expr) : MetaM (List Input) :=
  evalExpr (List Input) (mkApp (mkConst ``List [.zero]) (mkConst ``Redstone.Input)) e

unsafe def evalInput (e : Expr) : MetaM Input := evalExpr Input (mkConst ``Redstone.Input) e

unsafe def evalNat (e : Expr) : MetaM ℕ := evalExpr ℕ (mkConst ``Nat) e

/-! ### Names -/

/-- `camelCase` and anything that is not a letter or a digit become `kebab-case`. -/
def kebab (s : String) : String := Id.run do
  let mut out := ""
  let mut prevLower := false
  for c in s.toList do
    if c.isAlphanum then
      if c.isUpper && prevLower then out := out.push '-'
      out := out.push c.toLower
      prevLower := c.isLower || c.isDigit
    else
      if !out.endsWith "-" && !out.isEmpty then out := out.push '-'
      prevLower := false
  return (out.toList.reverse.dropWhile (· == '-')).reverse.foldl String.push ""

/-- The components of `n` after the longest common prefix with `ns`. -/
def stripPrefix (ns n : Name) : List String :=
  let rec go : List Name → List Name → List Name
    | a :: as, b :: bs => if a == b then go as bs else b :: bs
    | _, bs => bs
  let comps (n : Name) : List Name := n.components
  (go (comps ns) (comps n)).map toString

/-- A short label for a term: the names of the constants it applies, and its literals. -/
partial def label (ns : Name) (e : Expr) : String :=
  let e := e.consumeMData
  match e.getAppFn, e.getAppArgs with
  | .const ``List.take _, #[_, k, s] => s!"{label ns s}-take-{label ns k}"
  | .const ``OfNat.ofNat _, #[_, n, _] => label ns n
  | .const ``Bool.true _, _ => "t"
  | .const ``Bool.false _, _ => "f"
  | .lit (.natVal n), _ => toString n
  | .const c _, args =>
    if !(`Redstone).isPrefixOf c then ""
    else
      let own := kebab ("-".intercalate (stripPrefix ns c))
      let rest := (args.toList.map (label ns)).filter (· ≠ "")
      "-".intercalate ((if own.isEmpty then [] else [own]) ++ rest)
  | _, _ => ""

/-! ### Writing a scenario -/

def directionName : Direction → String
  | .down => "down" | .up => "up" | .north => "north" | .south => "south"
  | .west => "west" | .east => "east"

def posJson (p : Pos) : String := s!"[{p.x}, {p.y}, {p.z}]"

def str (s : String) : String := (Json.str s).compress

/-- The list `Items` of a container in SNBT, or the reason it cannot be written. -/
def itemsSnbt (items : Inventory) : Except String String := do
  let entries ← items.zipIdx.filterMapM fun (s, i) => do
    if s.isEmpty then return none
    unless s.components.isEmpty do throw s!"the stack of {s.id} has data components"
    return some s!"\{Slot:{i}b,id:\"{s.id}\",count:{s.count}}"
  return "Items:[" ++ ",".intercalate entries ++ "]"

/-- The saved data of a block entity in SNBT, for the kinds the theorems use. -/
def blockEntitySnbt (be : BlockEntity) : Except String String := do
  let speed (m : ℕ) : Except String String :=
    match m with
    | 1 => pure ""
    | 2 => pure ",speed_multiplier:2.0f"
    | m => throw s!"speed multiplier {m}"
  match be with
  | .hopper d => return s!"\{{← itemsSnbt d.items},TransferCooldown:{d.cooldownTime}}"
  | .chest d => return s!"\{{← itemsSnbt d.items}}"
  | .trappedChest d => return s!"\{{← itemsSnbt d.items}}"
  | .barrel d => return s!"\{{← itemsSnbt d.items}}"
  | .shulkerBox d => return s!"\{{← itemsSnbt d.items}}"
  | .dropper d => return s!"\{{← itemsSnbt d.items}}"
  | .dispenser d => return s!"\{{← itemsSnbt d.items}}"
  | .comparator d => return s!"\{OutputSignal:{(d.output : ℤ) - d.below}}"
  | .furnace d =>
    let recipes := ",".intercalate (d.recipesUsed.map fun (n, c) => s!"\"{n}\":{c}")
    return s!"\{{← itemsSnbt d.items},lit_time_remaining:{d.litTimeRemaining}s,\
      lit_total_time:{d.litTotalTime}s,cooking_time_spent:{d.cookingTimer}s,\
      cooking_total_time:{d.cookingTotalTime}s,RecipesUsed:\{{recipes}}{← speed d.speedMultiplier}}"
  | .brewingStand d =>
    return s!"\{{← itemsSnbt d.items},BrewTime:{d.brewTime}s,total_brew_time:{d.totalBrewTime}s,\
      Fuel:{d.fuel}b,total_fuel:{d.totalFuel}s{← speed d.speedMultiplier}}"
  | .crafter d =>
    let disabled := ",".intercalate
      ((d.disabled.zipIdx.filter (·.1)).map fun (_, i) => toString i)
    return s!"\{{← itemsSnbt d.items},crafting_ticks_remaining:{d.craftingTicksRemaining},\
      triggered:{d.triggered},disabled_slots:[I;{disabled}]}"
  | .lectern d =>
    match d.book with
    | none => return "{}"
    | some book =>
      unless book.components.isEmpty do throw "the book on the lectern has data components"
      let content ←
        match book.id, book.pages with
        | "minecraft:written_book", some n =>
          let pages := ",".intercalate ((List.range n).map fun i => s!"\"p{i}\"")
          pure s!",components:\{\"minecraft:written_book_content\":\{title:\"t\",author:\"a\",\
            pages:[{pages}]}}"
        | "minecraft:writable_book", some 0 => pure ""
        | id, _ => throw s!"the {id} on the lectern"
      return s!"\{Book:\{id:\"{book.id}\",count:1{content}},Page:{d.page}}"
  | be => throw s!"no SNBT writer for a block entity of type {be.typeName}"

/-- The saved data of a block entity, as the comparisons of this file take it. The book on a
lectern is compared without its data components: the model keeps the number of pages besides
them, a theorem writes a book of fifteen pages as that number alone, and the book the scenario
puts there has the pages as a component. -/
def comparable (be : BlockEntity) : BlockEntity :=
  match Component.Container.savedData be with
  | .lectern d => .lectern { d with book := d.book.map ({ · with components := [] }) }
  | be => be

/-- The entry of `blocks` for a cell, or the reason it cannot be written. The data of a block
entity is written unless it is that of a fresh one; what is written must read back. -/
def blockJson (l : Level) (p : Pos) (b : Block) : Except String String := do
  let state := toString b
  unless Block.parse? state == some b do throw s!"{state} does not parse back"
  let head := s!"\{\"pos\": {posJson p}, \"state\": {str state}"
  match l.blockEntities p with
  | none =>
    if (rules.block b).newBlockEntity.isSome then
      throw s!"the {state} at {posJson p} has no block entity"
    return head ++ "}"
  | some be =>
    let fresh := (rules.block b).newBlockEntity
    if fresh.isNone then throw s!"a block entity at {posJson p}, where {state} has none"
    let saved := comparable
    if fresh.map saved == some (saved be) then return head ++ "}"
    let snbt ← blockEntitySnbt be
    let back := (Runner.Snbt.parse snbt).toOption.bind (BlockEntity.ofNbt? be.typeName)
    unless back.map saved == some (saved be) do
      throw s!"the block entity at {posJson p} does not read back from {snbt}"
    return head ++ s!", \"nbt\": {str snbt}}"

/-- The action for an input, or the reason it cannot be written. -/
def actionJson (tick : ℕ) : Input → Except String String
  | .use p face =>
    pure s!"\{\"tick\": {tick}, \"type\": \"use\", \"pos\": {posJson p}, \
      \"face\": \"{directionName face}\"}"
  | .useItem p face item =>
    pure s!"\{\"tick\": {tick}, \"type\": \"use_item\", \"pos\": {posJson p}, \
      \"face\": \"{directionName face}\", \"item\": {str item}}"
  | .set p b flags => do
    unless Block.parse? (toString b) == some b do throw s!"{b} does not parse back"
    pure s!"\{\"tick\": {tick}, \"type\": \"set\", \"pos\": {posJson p}, \
      \"state\": {str (toString b)}, \"flags\": {flags}}"
  | .destroy p drop =>
    pure s!"\{\"tick\": {tick}, \"type\": \"destroy\", \"pos\": {posJson p}, \"drop\": {drop}}"
  | .kill _ => throw "a kill input"
  | .summon .. => throw "a summon input"

def inputPos : Input → Option Pos
  | .use p _ | .useItem p _ _ | .set p _ _ | .destroy p _ => some p
  | _ => none

/-- A box, as its two corners. -/
abbrev Bounds := Pos × Pos

def Bounds.add (b : Option Bounds) (p : Pos) : Option Bounds :=
  match b with
  | none => some (p, p)
  | some (lo, hi) =>
    some (⟨min lo.x p.x, min lo.y p.y, min lo.z p.z⟩, ⟨max hi.x p.x, max hi.y p.y, max hi.z p.z⟩)

def Bounds.union (a b : Option Bounds) : Option Bounds :=
  match b with
  | none => a
  | some (lo, hi) => Bounds.add (Bounds.add a lo) hi

def boundsOf (l : Level) : Option Bounds :=
  l.world.toList.foldl (fun b c => Bounds.add b c.1) none

/-- Why the level is not a raw load, if it is not. -/
def notRaw (l : Level) : Option String :=
  if l.gameTime ≠ 0 then some s!"game time {l.gameTime}"
  else if !l.ticks.isEmpty || !l.ticksToRun.isEmpty then some "scheduled ticks"
  else if !l.fluidTicks.isEmpty then some "scheduled fluid ticks"
  else if !l.blockEvents.isEmpty then some "block events"
  else if !l.entities.isEmpty then some "entities"
  else if !l.pendingBlockEntityTickers.isEmpty then some "pending block entity tickers"
  else if !l.recentTorchToggles.isEmpty then some "recent torch toggles"
  else if l.overflow then some "overflow"
  else none

def settingsJson (l : Level) : Except String (Option String) := do
  let mut out : List String := []
  if l.dayTime ≠ 6000 then out := out ++ [s!"\"dayTime\": {l.dayTime}"]
  if l.advanceTime then out := out ++ ["\"advanceTime\": true"]
  match l.weather with
  | .clear => pure ()
  | .rain => out := out ++ ["\"weather\": \"rain\""]
  | .thunder => out := out ++ ["\"weather\": \"thunder\""]
  if l.randomTickSpeed ≠ 0 then out := out ++ [s!"\"randomTickSpeed\": {l.randomTickSpeed}"]
  if l.blockDrops then out := out ++ ["\"blockDrops\": true"]
  if l.fireSpreadRadiusAroundPlayer ≠ 128 then
    out := out ++ [s!"\"fireSpreadRadiusAroundPlayer\": {l.fireSpreadRadiusAroundPlayer}"]
  return if out.isEmpty then none else some ("{" ++ ", ".intercalate out ++ "}")

def posLt (a b : Pos) : Bool :=
  a.x < b.x || (a.x == b.x && (a.y < b.y || (a.y == b.y && a.z < b.z)))

/-- The cells of the level in the order in which the scenario places them: the ticking block
entities in ticking order, then the rest by position. -/
def orderedCells (l : Level) : List (Pos × Block) :=
  let cells := (l.world.toList.toArray.qsort fun a b => posLt a.1 b.1).toList
  let tickers := l.blockEntityTickers.filterMap fun p => (cells.find? (·.1 == p))
  tickers ++ cells.filter fun c => !l.blockEntityTickers.contains c.1

/-- The number of game ticks of the two scenarios that ask whether a level is at rest. -/
def settleTicks : ℕ := 30

/-- The box of those two scenarios reaches this far beyond the blocks: no theorem says where a
poked contraption goes (a flying machine flies), a piston moves twelve blocks at most, and the
runner forgets what leaves the box. -/
def settleMargin : ℤ := 13

/-- A poke of the level: every air cell next to a block is set to glass and to air again, in
the order of the positions. Glass conducts nothing, lets light through and supports nothing
that is not there already, and it is gone before the game tick; what remains is that every
block of the level has been given a neighbour update and a shape update from each of its free
sides. A level that goes on as if nothing had happened is at rest for updates. -/
def pokeInputs (l : Level) : List Input :=
  let glass := (Block.parse? "minecraft:glass").getD .AIR
  let cells := l.world.toList.map (·.1)
  let around (p : Pos) : List Pos :=
    [⟨p.x - 1, p.y, p.z⟩, ⟨p.x + 1, p.y, p.z⟩, ⟨p.x, p.y - 1, p.z⟩, ⟨p.x, p.y + 1, p.z⟩,
      ⟨p.x, p.y, p.z - 1⟩, ⟨p.x, p.y, p.z + 1⟩]
  let free := (cells.flatMap around).filter fun q => l.blockAt q == .AIR && -64 ≤ q.y && q.y ≤ 319
  let free := (free.toArray.qsort posLt).toList.eraseDups
  free.flatMap fun q => [.set q glass, .set q .AIR]

/-- A run with its values. -/
structure Run where
  level : Level
  /-- The inputs of every game tick. -/
  schedule : List (List Input)
  /-- The lines of `blocks`. -/
  blocks : List String
  /-- The lines of `actions`, per game tick. -/
  actions : List (List String)
  settings : Option String
  bounds : Option Bounds
  modules : List Name
  thms : List Name
  /-- The namespace of the level's definition. -/
  levelNs : Name
  levelLabel : String
  scheduleLabel : String
  /-- The run has a part that stands for a claim about every number of ticks, or a cycle. -/
  note : String
  /-- How far the box of the scenario reaches beyond `bounds`. -/
  margin : ℤ := 1

def Run.ticks (r : Run) : ℕ := r.schedule.length

/-- `a` is a prefix of `b`: the same level and settings, and the same inputs as far as `a`
goes. -/
def Run.isPrefixOf (a b : Run) : Bool :=
  a.blocks == b.blocks && a.settings == b.settings && a.ticks ≤ b.ticks &&
    a.actions == b.actions.take a.ticks

def scenarioText (name : String) (r : Run) (box : Bounds) : String :=
  let actions := r.actions.flatten
  let lines (xs : List String) := ",\n".intercalate (xs.map ("    " ++ ·))
  "{\n" ++
  s!"  \"name\": {str name},\n" ++
  s!"  \"ticks\": {r.ticks},\n" ++
  s!"  \"box\": \{\"min\": {posJson box.1}, \"max\": {posJson box.2}},\n" ++
  (match r.settings with
    | some s => s!"  \"settings\": {s},\n"
    | none => "") ++
  s!"  \"blocks\": [\n{lines r.blocks}\n  ]" ++
  (if actions.isEmpty then "" else s!",\n  \"actions\": [\n{lines actions}\n  ]") ++
  "\n}\n"

/-! ### Frame 0 of a recorded trace against the theorem's level -/

/-- The differences between the level and frame 0 of the trace `text`. -/
def frame0Differences (l : Level) (text : String) : Except String (List String) := do
  let some line := (text.splitOn "\n").find? (·.startsWith "{\"tick\":0,")
    | throw "no frame 0"
  let line := if line.endsWith "," then line.toList.dropLast.foldl String.push "" else line
  let f ← Runner.parseFrame (← Json.parse line)
  let mut out : List String := []
  let sortCells (cs : List (Pos × Block)) := (cs.toArray.qsort fun a b => posLt a.1 b.1).toList
  if sortCells f.blocks ≠ sortCells l.world.toList then out := out ++ ["blocks"]
  let saved (be : Option BlockEntity) := be.map comparable
  for (p, be) in f.blockEntities do
    if saved be ≠ saved (l.blockEntities p) then out := out ++ [s!"block entity at {posJson p}"]
  for (p, _) in l.blockEntities.toList do
    if !f.blockEntities.any (·.1 == p) then out := out ++ [s!"no block entity at {posJson p}"]
  if f.tickers ≠ l.blockEntityTickers then out := out ++ ["ticking order"]
  if !f.scheduled.isEmpty || !f.blockEvents.isEmpty || !f.entities.isEmpty then
    out := out ++ ["something is pending"]
  return out

/-! ### The command -/

/-- The loose bound variables of the terms, as indices. -/
def looseVars (es : List Expr) : List ℕ :=
  let range := es.foldl (fun n e => max n e.looseBVarRange) 0
  (List.range range).filter fun i => es.any (·.hasLooseBVar i)

/-- The values that a bound variable of type `t` is given: both Booleans, every element of
`Fin k`, and `foreverTicks` for a natural number. Variables of other types are not handled. -/
def candidates (t : Expr) : MetaM (Option (List Expr)) := do
  let t := t.consumeMData
  if t.isConstOf ``Bool then return some [mkConst ``Bool.false, mkConst ``Bool.true]
  if t.isConstOf ``Nat then return some [mkNatLit foreverTicks]
  match t.getAppFn, t.getAppArgs with
  | .const ``Fin _, #[k] =>
    match k.nat? with
    | some k => return some (← (List.range k).mapM fun i => mkNumeral t i)
    | none => return none
  | _, _ => return none

/-- Every choice of a value for each variable, as substitutions for the loose bound variables
below `range`. -/
def assignments (range : ℕ) (vars : List (ℕ × List Expr)) : List (Array Expr) :=
  vars.foldl (init := [Array.replicate range (mkConst ``Bool.true)]) fun acc (i, cs) =>
    acc.flatMap fun s => cs.map fun c => s.set! i c

/-- A checkpoint level of a run made by `checkpoints`: the level after `k` game ticks of the
schedule `sched` from `base`. -/
structure Checkpoint where
  level : Level
  base : Expr
  sched : Expr
  /-- `none`: after the whole schedule. -/
  k : Option ℕ

/-- A term that stands for a run, so that the same run is evaluated once. -/
def runKey (base : Expr) (segs : Array Seg) : Expr :=
  segs.foldl (init := base) fun acc s =>
    let tag := match s with
      | .sched _ => `sched | .inputs _ => `inputs | .input _ => `input
      | .idle _ => `idle | .cycle _ => `cycle
    mkApp2 (mkConst tag) acc s.expr

/-- The kinds of the modules that `modules.tsv` lists (`lemmas`, `specs`, `exhaustive`). -/
def readKinds (path : String) : IO (List (Name × String)) := do
  -- Module names and kinds have no blanks, so dropping every blank trims them.
  let clean (s : String) : String := String.ofList (s.toList.filter (!·.isWhitespace))
  let lines := (← IO.FS.readFile path).splitOn "\n"
  return lines.filterMap fun line =>
    if line.startsWith "#" || (clean line).isEmpty then none
    else match line.splitOn "\t" with
      | [m, k] => some ((clean m).toName, clean k)
      | _ => none

/-- The kind of a module in `modules.tsv`: a line names the module itself, or, for the kind
`exhaustive`, an entry of which the module is a part. -/
def kindOf (kinds : List (Name × String)) (n : Name) : Option String :=
  (kinds.find? fun (m, k) => m == n || (k == "exhaustive" && m.isPrefixOf n)).map (·.2)

unsafe def exportAll : CommandElabM Unit := do
  let env ← getEnv
  let some outDir := (← IO.getEnv "THEOREM_SCENARIOS_OUT").map System.FilePath.mk
    | throwError "THEOREM_SCENARIOS_OUT is not set: run export.sh"
  let some traces ← IO.getEnv "THEOREM_TRACES"
    | throwError "THEOREM_TRACES is not set: run export.sh"
  let traceDirs : List System.FilePath := (traces.splitOn ":").map (⟨·⟩)
  let some kindsFile ← IO.getEnv "THEOREM_MODULES"
    | throwError "THEOREM_MODULES is not set: run export.sh"
  let kinds ← readKinds kindsFile
  IO.FS.createDirAll outDir
  let modules := env.header.moduleNames
  -- Both sets are computed once: `unfoldable` is asked for every constant a statement meets.
  let theoremModules : Std.HashSet Name := modules.foldl (init := {}) fun s n =>
    if (`RedstoneProps).isPrefixOf n && (kindOf kinds n).isNone then s.insert n else s
  let unfoldableModules : Std.HashSet Name := modules.foldl (init := theoremModules) fun s n =>
    if kindOf kinds n == some "lemmas" then s.insert n else s
  let isTheoremModule (n : Name) : Bool := theoremModules.contains n
  let unfoldable (n : Name) : Bool := unfoldableModules.contains n
  IO.println s!"modules: {(modules.filter isTheoremModule).size}"
  -- The statements, in a fixed order.
  let mut thms : Array (Name × Name × Expr) := #[]
  thms := env.constants.fold (init := thms) fun acc n info =>
    match info with
    | .thmInfo t =>
      match env.getModuleIdxFor? n with
      | some idx =>
        let m := modules[idx.toNat]!
        if isTheoremModule m && !isCheckpointLemma env n && !n.isInternalDetail then
          acc.push (n, m, t.type)
        else acc
      | none => acc
    | _ => acc
  thms := thms.qsort fun a b => a.1.toString < b.1.toString
  IO.println s!"theorems: {thms.size}"
  let mut levelCache : Std.HashMap Expr Level := {}
  let mut scheduleCache : Std.HashMap Expr Schedule := {}
  let mut checkpointBounds : Std.HashMap Expr (Option Bounds) := {}
  let mut checkpointIndex : Std.HashMap (ℕ × ℕ) (Array Checkpoint) := {}
  let mut runs : Array Run := #[]
  let mut seen : Std.HashMap Expr (Option ℕ) := {}
  let mut covered : Std.HashSet Name := {}
  -- The checkpoint levels of `X_run : runSchedule s l = X_n`. They bound what the run touches,
  -- and a later run that starts from one of them is a continuation of this run.
  for (_, _, type) in thms do
    match type.getAppFn, type.getAppArgs with
    | .const ``Eq _, #[_, lhs, .const last _] =>
      match lhs.getAppFn, lhs.getAppArgs, last with
      | .const ``Rules.runSchedule _, #[_, sched, base], .str pre s =>
        let stem := ((s.splitOn "_").dropLast |> "_".intercalate)
        let mut b : Option Bounds := checkpointBounds.getD base none
        let mut k := 1
        while env.contains (.str pre s!"{stem}_{k}") &&
            env.contains (.str pre s!"{stem}_run_{k}") do
          let l ← liftTermElabM <| evalLevel (mkConst (.str pre s!"{stem}_{k}"))
          b := Bounds.union b (boundsOf l)
          let key := (l.gameTime, l.subTickCount)
          checkpointIndex := checkpointIndex.insert key
            ((checkpointIndex.getD key #[]).push ⟨l, base, sched, some k⟩)
          k := k + 1
        checkpointBounds := checkpointBounds.insert base b
        -- The level the whole run ends in, which need not be the last checkpoint as a term
        -- (`mid := X_k.advance n`).
        if !type.hasLooseBVars then
          try
            let l ← liftTermElabM <| evalLevel (mkConst last)
            let key := (l.gameTime, l.subTickCount)
            checkpointIndex := checkpointIndex.insert key
              ((checkpointIndex.getD key #[]).push ⟨l, base, sched, none⟩)
          catch _ => pure ()
      | _, _, _ => pure ()
    | _, _ => pure ()
  IO.println s!"checkpoint levels: {checkpointIndex.fold (fun n _ a => n + a.size) 0}"
  for (thm, m, type) in thms do
    let found := visit unfoldable env thm type
    for f in found do
      let exprs := f.run.base :: f.run.segs.toList.filterMap fun
        | .idle n => if n.hasLooseBVars then none else some n
        | s => some s.expr
      let range := exprs.foldl (fun n e => max n e.looseBVarRange) 0
      let mut vars : List (ℕ × List Expr) := []
      let mut handled := true
      let mut numbers := false
      for i in looseVars exprs do
        match f.binders[i]? with
        | some t =>
          if t.consumeMData.isConstOf ``Nat then numbers := true
          match ← liftTermElabM <| candidates t with
          | some cs => vars := vars ++ [(i, cs)]
          | none => handled := false
        | none => handled := false
      unless handled do
        IO.println s!"SKIP {thm}: a run with a bound variable that is not a Boolean, a number or in a Fin"
        continue
      for subst in assignments range vars do
        let inst (e : Expr) : Expr := e.instantiate subst
        let base := inst f.run.base
        let key := runKey base (f.run.segs.map fun s =>
          match s with
          | .idle n => if n.hasLooseBVars then .idle (mkConst `forever) else .idle (inst n)
          | s => s.map inst)
        if let some known := seen[key]? then
          if let some i := known then
            runs := runs.modify i fun r => { r with
              modules := if r.modules.contains m then r.modules else r.modules ++ [m]
              thms := if r.thms.contains thm then r.thms else r.thms ++ [thm] }
            covered := covered.insert m
          continue
        seen := seen.insert key none
        try
          let level ←
            match levelCache[base]? with
            | some l => pure l
            | none =>
              let l ← try liftTermElabM <| evalLevel base
                catch ex =>
                  IO.println s!"SKIP {thm}: the level cannot be evaluated: {← ex.toMessageData.toString}"
                  continue
              levelCache := levelCache.insert base l
              pure l
          -- A level that is not a raw load is looked up among the checkpoints: the run then
          -- continues the run of that checkpoint.
          let mut root := base
          let mut rootLevel := level
          let mut schedule : List (List Input) := []
          let mut labels : List (Name → String) := []
          let mut bounds : Option Bounds := checkpointBounds.getD base none
          let mut fuel := 6
          while (notRaw rootLevel).isSome && fuel > 0 do
            fuel := fuel - 1
            let here := rootLevel
            match (checkpointIndex.getD (here.gameTime, here.subTickCount) #[]).find?
                (·.level.beqBlocks here) with
            | none => fuel := 0
            | some c =>
              let s ←
                match scheduleCache[c.sched]? with
                | some s => pure s
                | none =>
                  let s ← liftTermElabM <| evalSchedule c.sched
                  scheduleCache := scheduleCache.insert c.sched s
                  pure s
              match c.k with
              | some k =>
                schedule := s.take k ++ schedule
                let sched := c.sched
                labels := (fun (ns : Name) => s!"{label ns sched}-take-{k}") :: labels
              | none =>
                schedule := s ++ schedule
                let sched := c.sched
                labels := (fun (ns : Name) => label ns sched) :: labels
              root := c.base
              bounds := Bounds.union bounds (checkpointBounds.getD c.base none)
              rootLevel ←
                match levelCache[c.base]? with
                | some l => pure l
                | none =>
                  let l ← liftTermElabM <| evalLevel c.base
                  levelCache := levelCache.insert c.base l
                  pure l
          if let some why := notRaw rootLevel then
            -- Labelled relative to `Redstone`, the namespace of the model and the theorems.
            IO.println s!"SKIP {thm}: the level {label `Redstone base} is not a raw load ({why}) \
              and not a checkpoint of a run"
            continue
          let level := rootLevel
          -- The inputs, tick by tick.
          let mut pending : List Input := []
          let mut notes : List String :=
            if numbers then [s!"a bound number as {foreverTicks}"] else []
          -- Names are relative to the namespace of the level, whichever theorem states the run.
          let ns : Name :=
            match root.getAppFn with
            | .const c _ => c.getPrefix
            | _ => m

          let addTicks (schedule : List (List Input)) (pending : List Input)
              (ticks : List (List Input)) : List (List Input) × List Input :=
            match ticks with
            | [] => (schedule, pending)
            | t :: ts => (schedule ++ (pending ++ t) :: ts, [])
          for seg in f.run.segs do
            match seg with
            | .sched s =>
              let s := inst s
              (schedule, pending) := addTicks schedule pending (← liftTermElabM <| evalSchedule s)
              labels := labels ++ [fun (ns : Name) => label ns s]
            | .inputs is =>
              (schedule, pending) :=
                addTicks schedule pending [← liftTermElabM <| evalInputs (inst is)]
              labels := labels ++ [fun (_ : Name) => "step"]
            | .input i =>
              pending := pending ++ [← liftTermElabM <| evalInput (inst i)]
              labels := labels ++ [fun (_ : Name) => "input"]
            | .idle n =>
              let k ← if n.hasLooseBVars then pure foreverTicks
                else liftTermElabM <| evalNat (inst n)
              if n.hasLooseBVars then notes := notes ++ [s!"for ever as {foreverTicks} ticks"]
              (schedule, pending) := addTicks schedule pending (List.replicate k [])
              let text := if n.hasLooseBVars then "rest" else s!"idle{k}"
              labels := labels ++ [fun (_ : Name) => text]
            | .cycle p =>
              let p ← liftTermElabM <| evalNat (inst p)
              let k := min (cyclePeriods * p) (max cycleCap p)
              notes := notes ++ [s!"cycle of period {p}"]
              (schedule, pending) := addTicks schedule pending (List.replicate k [])
              labels := labels ++ [fun (_ : Name) => s!"cycle{p}"]
          if !pending.isEmpty then
            schedule := schedule ++ [pending]
            notes := notes ++ ["inputs without a game tick: one tick added"]
          if schedule.isEmpty then continue
          let made : Except String Run := do
            let blocks ← (orderedCells level).mapM fun (p, b) => blockJson level p b
            let actions ← schedule.zipIdx.mapM fun (is, t) => is.mapM (actionJson (t + 1))
            let positions := schedule.flatten.filterMap inputPos
            return {
              level, schedule, blocks, actions
              settings := ← settingsJson level
              bounds := Bounds.union (positions.foldl Bounds.add (boundsOf level)) bounds
              modules := [m], thms := [thm]
              levelNs := ns
              levelLabel := label ns root
              scheduleLabel := "-".intercalate ((labels.map (· ns)).filter (· ≠ ""))
              note := "; ".intercalate notes }
          match made with
          | .error err => IO.println s!"SKIP {thm}: {err}"
          | .ok r =>
            seen := seen.insert key (some runs.size)
            runs := runs.push r
            covered := covered.insert m
        catch ex =>
          IO.println s!"SKIP {thm}: {← ex.toMessageData.toString}"
  IO.println s!"runs found: {runs.size}"
  -- A run that is a prefix of another is covered by it; equal runs are joined. Among equal runs
  -- the one with the shortest name is kept, and then the first by name: the order is total, so
  -- the names of the scenarios do not change when theorems are added elsewhere.
  let runOrder (r : Run) : String :=
    s!"{r.levelNs}.{r.levelLabel}|{r.scheduleLabel}|{hash r.blocks}|{hash r.actions}"
  let sorted := runs.qsort fun a b =>
    a.ticks > b.ticks || (a.ticks == b.ticks &&
      (a.scheduleLabel.length < b.scheduleLabel.length ||
        (a.scheduleLabel.length == b.scheduleLabel.length && runOrder a < runOrder b)))
  let mut kept : Array Run := #[]
  for r in sorted do
    match kept.findIdx? (r.isPrefixOf ·) with
    | some i =>
      kept := kept.modify i fun q => { q with
        modules := q.modules ++ r.modules.filter (!q.modules.contains ·)
        thms := q.thms ++ r.thms.filter (!q.thms.contains ·)
        bounds := Bounds.union q.bounds r.bounds
        note := if q.ticks == r.ticks && q.note.isEmpty then r.note else q.note }
    | none => kept := kept.push r
  -- Is the level at rest for block updates? For every level two more scenarios: `settleTicks`
  -- game ticks without input, and the same after a poke.
  let levelKey (r : Run) : String :=
    s!"{r.levelNs}.{r.levelLabel}|{r.scheduleLabel}|{r.ticks}|{hash r.blocks}|{hash r.actions}"
  kept := kept.qsort fun a b => levelKey a < levelKey b
  let mut settled : Array Run := #[]
  for r in kept do
    if settled.any (fun q => q.blocks == r.blocks && q.settings == r.settings) then continue
    let pair := settled.size / 2 + 1
    let inputs := pokeInputs r.level
    let idle := { r with
      schedule := List.replicate settleTicks [], actions := List.replicate settleTicks []
      bounds := (inputs.filterMap inputPos).foldl Bounds.add r.bounds
      scheduleLabel := "settle-idle", note := s!"settle {pair}", margin := settleMargin }
    match inputs.mapM (actionJson 1) with
    | .error err => IO.println s!"SKIP the poke of {r.levelLabel}: {err}"
    | .ok actions =>
      let ticks := settleTicks - 1
      settled := (settled.push idle).push { idle with
        schedule := inputs :: List.replicate ticks [], actions := actions :: List.replicate ticks []
        scheduleLabel := "settle-poke" }
  -- Names: module, level, schedule.
  let short (s : String) (n : ℕ) : String :=
    if s.length > n then s!"{(s.toList.take (n - 6)).foldl String.push ""}-{(hash s) % 100000}"
    else s
  let named := (kept ++ settled).map fun r =>
    let base := kebab ("-".intercalate (stripPrefix `Redstone.Theorems r.levelNs))
    let sched := if r.scheduleLabel.isEmpty then "run" else r.scheduleLabel
    let name := s!"{short s!"{base}--{r.levelLabel}" 60}--{short sched 40}"
    (name, r)
  let sortKey (x : String × Run) : String := s!"{x.1}|{levelKey x.2}"
  let named := named.qsort fun a b => sortKey a < sortKey b
  let mut used : Std.HashSet String := {}
  let mut index : Array String := #[]
  let mut frameBad := 0
  for (stem, r) in named do
    let mut name := stem
    let mut n := 1
    while used.contains name do
      n := n + 1
      name := s!"{stem}-{n}"
    used := used.insert name
    let some bounds := r.bounds
      | IO.println s!"SKIP {r.thms.head!}: the level has no block"
    let margin := r.margin
    let box : Bounds :=
      (⟨bounds.1.x - margin, max (bounds.1.y - margin) (-64), bounds.1.z - margin⟩,
       ⟨bounds.2.x + margin, min (bounds.2.y + margin) 319, bounds.2.z + margin⟩)
    IO.FS.writeFile (outDir / s!"{name}.json") (scenarioText name r box)
    let tracePaths ← (traceDirs.map (· / s!"{name}.trace.json")).filterM (·.pathExists)
    let frame0 ←
      if let tracePath :: _ := tracePaths then
        match frame0Differences r.level (← IO.FS.readFile tracePath) with
        | .ok [] => pure "same"
        | .ok ds =>
          frameBad := frameBad + 1
          pure ("differs: " ++ ", ".intercalate ds)
        | .error err =>
          frameBad := frameBad + 1
          pure ("unreadable: " ++ err)
      else pure "no trace"
    let thmNames := " ".intercalate (r.thms.map toString)
    let mods := " ".intercalate ((r.modules.map toString).toArray.qsort (· < ·)).toList
    index := index.push <| "\t".intercalate [name, toString r.ticks, frame0, mods,
      s!"{r.levelNs}.{r.levelLabel}", r.scheduleLabel, r.note, thmNames]
  IO.FS.writeFile (outDir / "INDEX.tsv")
    ("scenario\tticks\tframe 0\tmodules\tlevel\tschedule\tnote\ttheorems\n" ++
      "\n".intercalate index.toList ++ "\n")
  IO.println s!"scenarios written: {index.size}; frame 0 differs or is unreadable: {frameBad}"
  for m in modules do
    if isTheoremModule m && !covered.contains m then IO.println s!"NO RUN in {m}"

end Redstone.TheoremScenarios

#eval Redstone.TheoremScenarios.exportAll
