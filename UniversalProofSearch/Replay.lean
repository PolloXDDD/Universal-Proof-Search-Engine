import UniversalProofSearch.Kernel

/-!
# Lean source export and independent replay

The normal path pretty-prints an ordinary proof term. If surface notation
loses information we also have a lossless constructor-level representation.
Each representation is parsed and elaborated in the original environment.
-/

namespace UniversalProofSearch
open Lean

structure Artifact where
  source : String
  term : String
  axioms : Array Name
  deriving Inhabited

def validIdentifier (s : String) : Bool :=
  match s.toList with
  | c :: cs => isIdFirst c && cs.all isIdRest && s != "_"
  | [] => false

private def labelBinders : Expr → Expr
  | .lam n d b bi =>
    let name := if b.hasLooseBVar 0 then n else `_unused
    .lam name d (labelBinders b) bi
  | e => e

def prettyTerm (env : Environment) (proof : Expr) (explicit := false) : IO String := do
  let opts := options |>.setBool `pp.funBinderTypes true |>.setBool `pp.proofs true |>.setBool `pp.deepTerms true
    |>.setBool `pp.all explicit |>.set `pp.maxSteps (400000 : Nat)
  let (fmt, _, _) ← (Meta.ppExpr (labelBinders proof)).toIO (coreContext opts) { env }
  return fmt.pretty 96

namespace Reify

private def name : Name → String
  | .anonymous => "Lean.Name.anonymous"
  | .num p i => s!"(Lean.Name.num {name p} {i})"
  | .str p s => s!"(Lean.Name.str {name p} {reprStr s})"

private def level : Level → String
  | .zero => "Lean.Level.zero"
  | .succ l => s!"(Lean.Level.succ {level l})"
  | .max x y => s!"(Lean.Level.max {level x} {level y})"
  | .imax x y => s!"(Lean.Level.imax {level x} {level y})"
  | .param n => s!"(Lean.Level.param {name n})"
  | .mvar _ => unreachable!

/-- A closed kernel expression as data. No trust in a pretty-printer is needed. -/
def expr : Expr → String
  | .bvar i => s!"(Lean.Expr.bvar {i})"
  | .sort u => s!"(Lean.Expr.sort {level u})"
  | .const n us =>
    s!"(Lean.Expr.const {name n} [{String.intercalate ", " (us.map level)}])"
  | .app f x => s!"(Lean.Expr.app {expr f} {expr x})"
  | .lam n t b _ => s!"(Lean.Expr.lam {name n} {expr t} {expr b} .default)"
  | .forallE n t b _ => s!"(Lean.Expr.forallE {name n} {expr t} {expr b} .default)"
  | .letE n t v b _ => s!"(Lean.Expr.letE {name n} {expr t} {expr v} {expr b} false)"
  | .lit (.natVal v) => s!"(Lean.Expr.lit (.natVal {v}))"
  | .lit (.strVal s) => s!"(Lean.Expr.lit (.strVal {reprStr s}))"
  | .proj n i v => s!"(Lean.Expr.proj {name n} {i} {expr v})"
  | .mdata _ e => expr e
  | .fvar _ | .mvar _ => unreachable!

end Reify

def indent (text : String) : String := "  " ++ text.replace "\n" "\n  "

def declaration (name : Name) (goal term : String) : String :=
  if !goal.contains "\n" && !goal.contains "--" && goal.length + name.toString.length ≤ 85 then
    s!"theorem {name} : {goal} :=\n{indent term}\n"
  else
    s!"theorem {name} : (\n{indent goal}\n) :=\n{indent term}\n"

/-- Parse the exact declaration in a clean copy of the imports. Check both the
replayed type and the proof against the independently elaborated target. -/
def replay (base : Environment) (name : Name) (goal : String) (target : Expr)
    (term : String) (imports : Array Name := #[`Lean]) (preamble := "")
    (opts : Options := options) : IO Artifact := do
  if base.contains name then throw <| IO.userError s!"'{name}' is already declared"
  let body := preamble ++ declaration name goal term
  let (finalEnv, msgs) ← Elab.process body base opts
  checkMessages msgs
  let some (.thmInfo thm) := finalEnv.checked.get.find? name
    | throw <| IO.userError "replay did not produce a theorem"
  unless Kernel.isDefEqGuarded finalEnv {} target thm.type do
    throw <| IO.userError "replay changed the requested proposition"
  let deps ← audit finalEnv name
  let header := String.join (imports.toList.map fun i => s!"import {i}\n")
  return ⟨header ++ "\n" ++ body, term, deps⟩

/-- Export a term only after the kernel checks its value directly, then verify
its textual form in an environment that lacks that candidate theorem. -/
def exportTerm (env : Environment) (name : Name) (goal : String) (target value : Expr)
    (imports : Array Name := #[`Lean]) (preferred : Option String := none) : IO Artifact := do
  if value.hasMVar || value.hasFVar || value.hasLooseBVars || value.hasSorry then
    throw <| IO.userError "the proof term is incomplete"
  match checkTerm env name target value with
  | .error e => throw <| IO.userError (← (e.toMessageData options).toString)
  | .ok checked => discard <| audit checked name
  if let some text := preferred then
    try return ← replay env name goal target text imports
    catch _ => pure ()
  for explicit in [false, true] do
    try
      let text ← prettyTerm env value explicit
      if !explicit && (value.find? (·.isConstOf ``Classical.propDecidable)).isSome then
        return ← replay env name goal target ("by\n  classical\n  exact (\n" ++ indent (indent text) ++ "\n  )") imports
      return ← replay env name goal target text imports
    catch _ => pure ()
  replay env name goal target s!"by_elab return {Reify.expr value}" imports

end UniversalProofSearch
