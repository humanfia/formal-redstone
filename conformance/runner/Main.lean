import Runner

/-!
# `runner`: the command line

    runner [--max-diffs N] [--trace PATH] <scenario.json | directory>...
    runner --self-check

For every scenario (a directory stands for the scenarios under it, in the order of their
paths) the runner prints one line, a JSON object:

    {"scenario": "<path>", "trace": "<path>", "status": "pass" | "diverged" | "overflow" | "error",
     "tick": <the game tick of the first difference, or null>,
     "divergences": [{"field", "pos", "entity", "expected", "got"}, ...],
     "totalDivergences": <number>, "error": <message, or null>}

`divergences` holds at most `N` of the differences of that game tick (`--max-diffs`, 8 by
default), `totalDivergences` counts all of them. The trace of `.../scenarios/<unit>/<name>.json`
is `.../traces/<unit>/<name>.trace.json` (`Runner.tracePath`); `--trace` names it instead, for
one scenario. A scenario that cannot be read, or has no trace, has the status `error`.

`--self-check` compares the container signal of the model with `Float32`
(`Runner.signalSelfCheck`) and prints `{"cases": <number>, "bad": [<case>, ...]}`.

The exit code is 0 when every scenario was run, whatever its status, and 2 on a usage error or
a path that does not exist. `conformance/driver/driver.py` runs it on many scenarios at once and
sums up.
-/

open Lean (Json toJson)
open Runner

/-- The scenarios under a path: the path itself if it is a file, the `.json` files under it, in
the order of their paths, if it is a directory. -/
partial def collect (path : System.FilePath) : IO (List System.FilePath) := do
  if ← path.isDir then
    let entries := (← path.readDir).qsort (·.fileName < ·.fileName)
    return (← entries.toList.mapM (collect ·.path)).flatten
  else if path.extension == some "json" then return [path]
  else return []

/-- The line of one scenario. -/
def result (scenario trace : System.FilePath) (status : String) (tick : Option Nat := none)
    (divergences : List Divergence := []) (maxDiffs : Nat := 0) (error : Option String := none) :
    Json :=
  Json.mkObj [
    ("scenario", toJson scenario.toString),
    ("trace", toJson trace.toString),
    ("status", toJson status),
    ("tick", match tick with | some t => toJson t | none => Json.null),
    ("divergences", Json.arr ((divergences.take maxDiffs).map Divergence.toJson).toArray),
    ("totalDivergences", toJson divergences.length),
    ("error", match error with | some e => toJson e | none => Json.null)]

/-- Runs one scenario against its trace. -/
def runOne (maxDiffs : Nat) (scenario trace : System.FilePath) : IO Json := do
  let error (msg : String) := result scenario trace "error" (error := some msg)
  if !(← trace.pathExists) then
    return error s!"no trace at {trace}; record it with conformance/recorder/record.sh"
  let texts ← try
      pure (Except.ok (← IO.FS.readFile scenario, ← IO.FS.readFile trace))
    catch e => pure (Except.error (toString e))
  let (scenarioText, traceText) ← match texts with
    | .ok t => pure t
    | .error e => return error e
  let outcome : Except String Outcome := do
    let s ← parseScenario (← Json.parse scenarioText)
    let frames ← parseTrace (← Json.parse traceText)
    runScenario s frames
  return match outcome with
    | .error e => error e
    | .ok .pass => result scenario trace "pass"
    | .ok (.diverged t ds) => result scenario trace "diverged" (some t) ds maxDiffs
    | .ok (.overflow t ds) => result scenario trace "overflow" (some t) ds maxDiffs

def usage : String :=
  "usage: runner [--max-diffs N] [--trace PATH] <scenario.json | directory>...\n" ++
  "       runner --self-check"

structure Options where
  maxDiffs : Nat := 8
  trace : Option System.FilePath := none
  selfCheck : Bool := false
  paths : List System.FilePath := []

def parseArgs : List String → Options → Except String Options
  | [], o => pure { o with paths := o.paths.reverse }
  | "--max-diffs" :: n :: rest, o =>
    match n.toNat? with
    | some n => parseArgs rest { o with maxDiffs := n }
    | none => throw s!"--max-diffs needs a number, not `{n}`"
  | "--trace" :: p :: rest, o => parseArgs rest { o with trace := some p }
  | ["--max-diffs"], _ | ["--trace"], _ => throw "an option at the end needs a value"
  | "--self-check" :: rest, o => parseArgs rest { o with selfCheck := true }
  | a :: rest, o =>
    if a.startsWith "-" then throw s!"unknown option `{a}`"
    else parseArgs rest { o with paths := a :: o.paths }

def main (args : List String) : IO UInt32 := do
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let fail (msg : String) : IO UInt32 := do
    stderr.putStrLn s!"runner: {msg}\n{usage}"
    return 2
  if args.contains "--help" || args.contains "-h" then
    IO.println usage
    return 0
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => return ← fail e
  if o.selfCheck then
    unless o.paths.isEmpty && o.trace.isNone do
      return ← fail "--self-check takes no scenarios"
    let (cases, bad) := signalSelfCheck ()
    IO.println (Json.mkObj [("cases", toJson cases), ("bad", toJson bad)]).compress
    return 0
  if o.paths.isEmpty then return ← fail "no scenarios"
  for p in o.paths do
    unless ← p.pathExists do return ← fail s!"no such file or directory: {p}"
  let files := (← o.paths.mapM collect).flatten
  if o.trace.isSome && files.length != 1 then
    return ← fail "--trace goes with exactly one scenario"
  for f in files do
    let line ← runOne o.maxDiffs f (o.trace.getD (tracePath f))
    stdout.putStrLn line.compress
    stdout.flush
  return 0
