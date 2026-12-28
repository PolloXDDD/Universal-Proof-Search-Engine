import Tests.Fixtures

theorem accumulator : ∀ n a, Workshop.accumulate n a = a + 3*n :=
  fun (n a : Nat) =>
    Nat.rec (motive := fun (x : Nat) => ∀ (a : Nat), Workshop.accumulate x a = a + 3 * x)
      (fun (a : Nat) => Eq.refl a)
      (fun (n : Nat) (n_ih : ∀ (a : Nat), Workshop.accumulate n a = a + 3 * n) (a : Nat) =>
        Eq.mpr
          (congrArg (fun (_a : Nat) => _a = (a.add (Nat.mul 3 n)).succ.succ.succ)
            (n_ih a.succ.succ.succ))
          (Lean.Grind.CommRing.eq_normS
            (Lean.RArray.branch 1 (Lean.RArray.leaf a) (Lean.RArray.leaf n))
            (((((Lean.Grind.CommRing.Expr.var 0).add
                          (Lean.Grind.CommRing.Expr.num (Int.ofNat 1))).add
                      (Lean.Grind.CommRing.Expr.num (Int.ofNat 1))).add
                  (Lean.Grind.CommRing.Expr.num (Int.ofNat 1))).add
              ((Lean.Grind.CommRing.Expr.num (Int.ofNat 3)).mul (Lean.Grind.CommRing.Expr.var 1)))
            (((((Lean.Grind.CommRing.Expr.var 0).add
                          ((Lean.Grind.CommRing.Expr.num (Int.ofNat 3)).mul
                            (Lean.Grind.CommRing.Expr.var 1))).add
                      (Lean.Grind.CommRing.Expr.num (Int.ofNat 1))).add
                  (Lean.Grind.CommRing.Expr.num (Int.ofNat 1))).add
              (Lean.Grind.CommRing.Expr.num (Int.ofNat 1)))
            (Eq.refl true)))
      n a
