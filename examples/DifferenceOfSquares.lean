import Init

theorem differenceOfSquares : ∀ a b : Int, (a+b)*(a-b) = a^2 - b^2 :=
  fun (a b : Int) =>
    Eq.trans
      (Eq.symm
        (Lean.Grind.CommRing.Expr.denote_toPolyX_k
          (Lean.RArray.branch 1 (Lean.RArray.leaf a) (Lean.RArray.leaf b)) false
          (((Lean.Grind.CommRing.Expr.var 0).add (Lean.Grind.CommRing.Expr.var 1)).mul
            ((Lean.Grind.CommRing.Expr.var 0).sub (Lean.Grind.CommRing.Expr.var 1)))))
      (Lean.Grind.CommRing.Expr.denote_toPolyX_k
        (Lean.RArray.branch 1 (Lean.RArray.leaf a) (Lean.RArray.leaf b)) false
        (((Lean.Grind.CommRing.Expr.var 0).pow 2).sub ((Lean.Grind.CommRing.Expr.var 1).pow 2)))
