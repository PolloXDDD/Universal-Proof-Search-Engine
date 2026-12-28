import UniversalProofSearch.Closure

namespace UniversalProofSearch
open Lean Meta

inductive Engine where
  | all
  | closure
  | enumeration
  deriving BEq, Inhabited

def Engine.parse : String → Except String Engine
  | "all" => .ok .all
  | "closure" => .ok .closure
  | "enumeration" => .ok .enumeration
  | s => .error s!"unknown engine '{s}'"

def Engine.enumerates (e : Engine) : Bool := e == .all || e == .enumeration

structure ExactConfig where
  engine : Engine := .all
  height : Nat := 3
  deriving Inhabited

/-- The finite part of proof search. Each procedure has a fixed mathematical
rule set. Failing to derive a fact supplies no negative evidence. -/
def deduce (target : Expr) (cfg : ExactConfig := {}) (premises : Array Expr := #[]) :
    MetaM (Option Derivation) :=
  underBinders target fun body => do
    if cfg.engine == .all || cfg.engine == .closure then
      if let some proof ← reflexivity body then
        return some { proof, method := "reflexivity" }
      if let some d ← Closure.prove body cfg.height premises then return some d
    return none

end UniversalProofSearch
