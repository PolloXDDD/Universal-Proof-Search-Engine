import UniversalProofSearch

open Lean UniversalProofSearch

namespace CLI

def help := "Universal Proof Search Engine (Lean 4)

Usage
  upse [options] '∀ P : Prop, P → P'
  upse [options] --batch < requests.jsonl

With no argument, the proposition is read from standard input.

Options
  --name ID          Theorem name (default: generatedProof)
  --import MODULE    Import a trusted Lean module. Repeatable, default: Lean
  --engine NAME      all (default), closure, congruence, sequent, bdd,
                     decide, polynomial, elimination, witness, rewrite, induction,
                     enumeration
  --height N         Dependent application and rewrite depth (default: 3)
  --numerals N       Enumerate Nat and Int witnesses up to magnitude N (default: 16)
  --max-size N       Last exhaustive tree size, inclusive (default: 10)
  --unbounded        Remove the size limit and wait for a proof
  --jobs N           Number of workers for each layer (default: 1)
  --timeout-ms N     Cooperative search time limit, excluding loading and replay
  -o, --output FILE  Save a verified Lean file, refusing to overwrite
  --json             Emit a machine-readable result with separate timings
  --batch            Read one JSON object per line with goal and optional name
  --help             Display this text

Exit codes: 0 proved, 1 unknown or timeout, 2 invalid input or failure.
Batch mode returns 0 after processing the stream. Check each result's status."

structure Args where
  settings : Settings := {}
  name : String := "generatedProof"
  imports : Array Name := #[]
  output : Option String := none
  goal : Option String := none
  json : Bool := false
  batch : Bool := false

def natural (key value : String) : Except String Nat :=
  match value.toNat? with
  | some n => .ok n
  | none => .error s!"{key} expects a natural number"

def parse (args : List String) (a : Args := {}) : Except String Args := do
  match args with
  | [] =>
    if a.batch && (a.goal.isSome || a.output.isSome) then
      throw "--batch uses standard input and JSON output only"
    if a.imports.isEmpty then return { a with imports := #[`Lean] }
    return a
  | "--json" :: rest => parse rest { a with json := true }
  | "--batch" :: rest => parse rest { a with batch := true, json := true }
  | "--unbounded" :: rest => parse rest { a with settings.maxSize := none }
  | "--engine" :: e :: rest => parse rest { a with settings.engine := ← Engine.parse e }
  | "--height" :: n :: rest =>
    parse rest { a with settings.height := ← natural "--height" n }
  | "--numerals" :: n :: rest =>
    parse rest { a with settings.numerals := ← natural "--numerals" n }
  | "--max-size" :: n :: rest =>
    parse rest { a with settings.maxSize := some (← natural "--max-size" n) }
  | "--timeout-ms" :: n :: rest =>
    parse rest { a with settings.timeoutMs := some (← natural "--timeout-ms" n) }
  | "--jobs" :: n :: rest =>
    let jobs ← natural "--jobs" n
    if jobs == 0 || jobs > 256 then throw "--jobs must be between 1 and 256"
    parse rest { a with settings.jobs := jobs }
  | "--import" :: m :: rest =>
    unless (m.splitOn ".").all validIdentifier do throw s!"invalid module name '{m}'"
    parse rest { a with imports := a.imports.push m.toName }
  | "--name" :: n :: rest => parse rest { a with name := n }
  | "--output" :: path :: rest | "-o" :: path :: rest =>
    parse rest { a with output := some path }
  | arg :: rest =>
    if arg.startsWith "-" then throw s!"unknown option or missing value: {arg}"
    if a.goal.isSome then throw "quote the entire Lean proposition as one argument"
    parse rest { a with goal := some arg }

def reportError (json : Bool) (message : String) : IO Unit := do
  if json then
    IO.println (Json.mkObj [("status", .str "error"), ("error", .str message)]).compress
  else
    IO.eprintln s!"upse: {message}"

def stream (s : Session) (cfg : Settings) : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trimAscii.isEmpty then continue
    try
      let req : Request ← IO.ofExcept <| Json.parse line >>= fromJson?
      let ans ← solve s cfg req
      output.putStrLn (ans.json req).compress
    catch err => reportError true err.toString
    output.flush

def run (args : Args) : IO UInt32 := do
  let session ← Session.load args.imports
  if args.batch then
    stream session args.settings
    return 0
  let goal ← match args.goal with
    | some text => pure text
    | none => (← IO.getStdin).readToEnd
  let req : Request := ⟨goal.trimAscii.copy, args.name⟩
  let answer ← solve session args.settings req
  if let some artifact := answer.artifact then
    if let some path := args.output then
      IO.FS.withFile path .writeNew fun h => h.putStr artifact.source
    else if !args.json then
      (← IO.getStdout).putStr artifact.source
  else if !args.json then
    IO.eprintln s!"{answer.status}: no verified proof within the search budget"
  if args.json then IO.println (answer.json req).compress
  return if answer.artifact.isSome then 0 else 1

end CLI

unsafe def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    IO.println CLI.help
    return 0
  try
    let cfg ← IO.ofExcept <| CLI.parse args
    enableInitializersExecution
    CLI.run cfg
  catch e =>
    CLI.reportError (args.contains "--json" || args.contains "--batch") e.toString
    return 2
