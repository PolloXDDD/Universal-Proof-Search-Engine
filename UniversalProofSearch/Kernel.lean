import Lean
import UniversalProofSearch.Certificate

/-!
# Certificate interpretation and trust boundary

A successful check always creates a fresh theorem declaration in a persistent
environment. The caller never installs a candidate in the base environment.
-/

namespace UniversalProofSearch
open Lean

/-- A declaration's index is fixed for the duration of a search. -/
def alphabet (env : Environment) : Array Name :=
  let imported := env.header.moduleData.foldl (fun names m => names ++ m.constNames) #[]
  env.constants.foldStage2 (fun names n _ => names.push n) imported

namespace Certificate

/-- A bounded constructor can run out of resources without invalidating a code. -/
inductive Failure where
  | malformed
  | resource
  deriving BEq, Repr

private def symbol (names : Thunk (Array Name)) (i : Nat) : Except Failure Name :=
  match names.get[i]? with
  | some n => .ok n
  | none => .error .malformed

/-- Interpret one certificate. Only `intro` reads an expected type. All domains
can also be written explicitly. Numeric universe levels are unary in the kernel. -/
def interpret (names : Thunk (Array Name)) (limit : Nat) (depth : Nat)
    (expected : Option Expr) : Certificate → Except Failure Expr
  | .var i => if i < depth then .ok (.bvar i) else .error .malformed
  | .app f x => do
    return .app (← f.interpret names limit depth none) (← x.interpret names limit depth none)
  | .intro b => do
    let some (.forallE n t u bi) := expected.map Expr.consumeMData | throw .malformed
    return .lam n t (← b.interpret names limit (depth + 1) (some u)) bi
  | .lam t b => do
    return .lam `x (← t.interpret names limit depth none)
      (← b.interpret names limit (depth + 1) none) .default
  | .pi t b => do
    return .forallE `x (← t.interpret names limit depth none)
      (← b.interpret names limit (depth + 1) none) .default
  | .localDef t v b => do
    return .letE `x (← t.interpret names limit depth none)
      (← v.interpret names limit depth none) (← b.interpret names limit (depth + 1) none) false
  | .sort u => do
    if u > limit then throw .resource
    return .sort (Level.ofNat u)
  | .const s us => do
    let n ← symbol names s
    if us.any (· > limit) then throw .resource
    return .const n (us.map Level.ofNat)
  | .proj s i v => do
    return .proj (← symbol names s) i (← v.interpret names limit depth none)
  | .natLit n => .ok (.lit (.natVal n))
  | .strLit cs => do
    let chars := cs.map Char.ofNat
    if chars.map Char.toNat != cs then throw .malformed
    return .lit (.strVal (String.ofList chars))

end Certificate

def options (heartbeats : Nat := 800000) (depth : Nat := 4096) : Options :=
  ({} : Options).setBool `Elab.async false |>.setBool `autoImplicit false
    |>.set `maxHeartbeats heartbeats |>.set `maxRecDepth depth

def coreContext (opts : Options := options) (source := "") : Core.Context :=
  { fileName := "<upse>", fileMap := FileMap.ofString source, options := opts }

def diagnostics (messages : MessageLog) : IO String := do
  let errors := messages.toList.filter (·.severity == .error)
  return String.intercalate "\n" (← errors.mapM (·.toString))

def checkMessages (messages : MessageLog) : IO Unit := do
  if messages.hasErrors then throw <| IO.userError (← diagnostics messages)

/-- Parse a single closed proposition, separately from the proof and declaration.
As with `lean` itself, source terms and imported modules must be trusted. -/
def elaborate (env : Environment) (source : String) : IO Expr := do
  let stx ← IO.ofExcept (Parser.runParserCategory env `term source)
  let action : Elab.TermElabM Expr := do
    let t ← Elab.Term.elabType stx
    Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let t ← instantiateMVars t
    unless ← Meta.isProp t do throwError "the goal must be a proposition"
    return t
  let (t, s, _, _) ← action.toIO (coreContext options source) { env } {} {} {} {}
  checkMessages s.messages
  if t.hasMVar || t.hasLevelParam || t.hasFVar || t.hasLooseBVars then
    throw <| IO.userError "the goal must be closed with fixed universe levels"
  if t.hasSorry then throw <| IO.userError "placeholders are forbidden in the goal"
  return t

/-- The only permitted non-computational axioms in a result. -/
def standardAxiom (n : Name) : Bool :=
  n == ``propext || n == ``Classical.choice || n == ``Quot.sound

def audit (env : Environment) (name : Name) : IO (Array Name) := do
  let some (.thmInfo thm) := env.checked.get.find? name
    | throw <| IO.userError s!"no kernel theorem named {name}"
  if thm.value.hasSorry || thm.type.hasSorry then
    throw <| IO.userError "proof or type contains a placeholder"
  let deps ← (collectAxioms name : CoreM (Array Name)).toIO' coreContext { env }
  let disallowed := deps.filter (!standardAxiom ·)
  unless disallowed.isEmpty do
    throw <| IO.userError s!"nonstandard axiom dependencies: {disallowed}"
  return deps

/-- Universe arity is fixed by the environment. A mismatch can never be
repaired by increasing the kernel allowance. -/
def validArities (env : Environment) (term : Expr) : Bool :=
  (term.find? fun e => match e with
    | .const name levels =>
      match env.find? name with
      | some info => info.levelParams.length != levels.length || info.isUnsafe
      | none => true
    | _ => false).isNone

/-- Explicitly check, even if the calling environment has debugging options set. -/
def checkTerm (env : Environment) (name : Name) (target proof : Expr)
    (heartbeats : Nat := 800000) (depth : Nat := 4096) :
    Except Kernel.Exception Environment :=
  let decl := Declaration.thmDecl { name, levelParams := [], type := target, value := proof }
  let hb := heartbeats * 1000
  env.addDeclCore (if hb < USize.size then hb.toUSize else 0)
    (if depth < USize.size then depth.toUSize else 0) decl none (doCheck := true)

def transient : Kernel.Exception → Bool
  | .deterministicTimeout | .deepRecursion | .excessiveMemory | .interrupted | .other _ => true
  | _ => false

end UniversalProofSearch
