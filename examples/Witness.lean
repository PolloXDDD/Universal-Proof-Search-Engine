import Init

theorem symbolicWitness : ∀ a b : Nat, ∃ k : Nat, 2*k + 2 = a*a + a*a + 4*b + 10 :=
  fun (a b : Nat) =>
    Exists.intro (a ^ 2 + 2 * b + 4)
      (Lean.Grind.CommRing.eq_normS
        (Lean.RArray.branch 1 (Lean.RArray.leaf a) (Lean.RArray.leaf b))
        (((Lean.Grind.CommRing.Expr.num (Int.ofNat 2)).mul
              ((((Lean.Grind.CommRing.Expr.var 0).pow 2).add
                    ((Lean.Grind.CommRing.Expr.num (Int.ofNat 2)).mul
                      (Lean.Grind.CommRing.Expr.var 1))).add
                (Lean.Grind.CommRing.Expr.num (Int.ofNat 4)))).add
          (Lean.Grind.CommRing.Expr.num (Int.ofNat 2)))
        (((((Lean.Grind.CommRing.Expr.var 0).mul (Lean.Grind.CommRing.Expr.var 0)).add
                  ((Lean.Grind.CommRing.Expr.var 0).mul (Lean.Grind.CommRing.Expr.var 0))).add
              ((Lean.Grind.CommRing.Expr.num (Int.ofNat 4)).mul
                (Lean.Grind.CommRing.Expr.var 1))).add
          (Lean.Grind.CommRing.Expr.num (Int.ofNat 10)))
        (Eq.refl true))
