import UniversalProofSearch.Closure
import UniversalProofSearch.Congruence
import UniversalProofSearch.DecisionDiagram
import UniversalProofSearch.Sequent
import UniversalProofSearch.Polynomial
import UniversalProofSearch.Linear

namespace UniversalProofSearch
open Lean Meta

inductive Engine where
  | all
  | closure
  | congruence
  | polynomial
  | elimination
  | decide
  | sequent
  | bdd
  | enumeration
  deriving BEq, Inhabited

def Engine.parse : String → Except String Engine
  | "all" => .ok .all
  | "closure" => .ok .closure
  | "congruence" => .ok .congruence
  | "polynomial" => .ok .polynomial
  | "elimination" => .ok .elimination
  | "decide" => .ok .decide
  | "sequent" => .ok .sequent
  | "bdd" => .ok .bdd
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
    if cfg.engine == .all || cfg.engine == .congruence then
      if let some d ← Congruence.prove body premises then return some d
    if cfg.engine == .all || cfg.engine == .decide then
      if let some d ← Polynomial.compute body then return some d
    if cfg.engine == .all || cfg.engine == .polynomial then
      if let some d ← Polynomial.prove body then return some d
    if cfg.engine == .all || cfg.engine == .elimination then
      if let some d ← Linear.prove body premises then return some d
    if cfg.engine == .sequent then return ← Sequent.prove body premises
    if cfg.engine == .all || cfg.engine == .bdd then
      if let some diagram ← DecisionDiagram.prove body premises then
        if cfg.engine == .bdd then return some diagram
        -- A true diagram permits a compact reconstruction. If constructive
        -- derivation fails, refute the negated goal before using the full DAG.
        for classical in [false, true] do
          if let some d ← Sequent.prove body premises classical then
            let metrics := { d.metrics with
              nodes := diagram.metrics.nodes
              applications := diagram.metrics.applications
              merged := diagram.metrics.merged
              cacheHits := d.metrics.cacheHits + diagram.metrics.cacheHits }
            return some { d with metrics }
        return some diagram
    return none

end UniversalProofSearch
